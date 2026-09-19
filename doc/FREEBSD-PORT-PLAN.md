# FreeBSD Page Clustering (PGCL) Architectural Blueprint & Port Plan
**Instantiating Tessera's Clustered Virtual Memory in the FreeBSD VM Subsystem**

**Status:** Authoritative Architectural Blueprint  
**Location:** `~/src/tessera/docs/FREEBSD-PORT-PLAN.md` (canonical: `~/src/tessera/doc/FREEBSD-PORT-PLAN.md`)  
**Target Source Tree:** `/home/nyc/src/freebsd/` (FreeBSD Kernel `sys/`)  
**Foundational Theory:** Tessera Formal Development ([`RESULTS.md`](file:///home/nyc/src/tessera/doc/RESULTS.md), [`Refinement.lean`](file:///home/nyc/src/tessera/proof/Tessera/Refinement.lean), [`shootdown_iris.v`](file:///home/nyc/src/tessera/hardware/rocq/shootdown_iris.v))

---

## Table of Contents

1. [Executive Summary & Motivation](#1-executive-summary--motivation)
2. [Why FreeBSD is the Ideal Host for Tessera](#2-why-freebsd-is-the-ideal-host-for-tessera)
3. [The Core Architectural Decoupling: KAU vs. MMG](#3-the-core-architectural-decoupling-kau-vs-mmg)
4. [Overcoming Navarro's Superpage Dilemma in FreeBSD](#4-overcoming-navarros-superpage-dilemma-in-freebsd)
   - [4.1 The 512:1 Assembly Ratio Collapse](#41-the-5121-assembly-ratio-collapse)
   - [4.2 The Fork Preemptive Demotion Hazard](#42-the-fork-preemptive-demotion-hazard)
   - [4.3 How Tessera Solves Both by Construction](#43-how-tessera-solves-both-by-construction)
5. [Subsystem-by-Subsystem Technical Blueprint](#5-subsystem-by-subsystem-technical-blueprint)
   - [5.1 Parameterization & Configuration (`sys/vm/vm_param.h`)](#51-parameterization--configuration-sysvmvm_paramh)
   - [5.2 Physical Frame Management (`sys/vm/vm_page.h`, `vm_page.c`)](#52-physical-frame-management-sysvmvm_pageh-vm_pagec)
   - [5.3 Superpage Reservation Management (`sys/vm/vm_reserv.h`, `vm_reserv.c`)](#53-superpage-reservation-management-sysvmvm_reservh-vm_reservc)
   - [5.4 Machine-Dependent Translation & PV Tracking (`sys/amd64/amd64/pmap.c`)](#54-machine-dependent-translation--pv-tracking-sysamd64amd64pmapc)
   - [5.5 Eliminating the FreeBSD Analog of Linux Bug #143](#55-eliminating-the-freebsd-analog-of-linux-bug-143)
   - [5.6 Fault Handling & Fault-Around (`sys/vm/vm_fault.c`)](#56-fault-handling--fault-around-sysvmvm_faultc)
   - [5.7 User-Space ABI Preservation](#57-user-space-abi-preservation)
6. [Multi-Architecture Strategy (amd64, arm64, riscv)](#6-multi-architecture-strategy-amd64-arm64-riscv)
7. [Verification, Conformance & Testing Strategy](#7-verification-conformance--testing-strategy)
8. [Phased Implementation Roadmap](#8-phased-implementation-roadmap)

---

## 1. Executive Summary & Motivation

The FreeBSD virtual memory subsystem represents one of the most mature, elegant, and modular implementations of the Mach VM architecture. In 2002, Juan Navarro, Alan L. Cox, Peter Druschel, and collaborators introduced transparent superpage management to FreeBSD ([`sys/vm/vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c)), setting the benchmark for commodity operating systems.

However, modern server and client hardware has outgrown traditional 4 KiB-centric assumptions:
1. **Metadata & Lock Contention:** Terabyte-scale physical memories impose crushing pressure on the global [`vm_page_array`](file:///home/nyc/src/freebsd/vm/vm_page.c), page queues, and per-page locking domains.
2. **Superpage Assembly Fragility:** Forming 2 MiB superpages requires assembling 512 contiguous, aligned 4 KiB base pages ($N = 512$). Under memory pressure, physical fragmentation causes speculative reservations in [`vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c) to break and collapse.
3. **COW Fragmentation on `fork()`:** Standard copy-on-write breaks physical contiguity down to 4 KiB, forcing Navarro's reservation engine to perform expensive preemptive demotions at `fork()`.

This blueprint specifies the adaptation of **Page Clustering (PGCL)**—grounded in the formal verification theorems of **Tessera**—into the **FreeBSD kernel** (`/home/nyc/src/freebsd`). 

By decoupling the **Kernel Allocation Unit (KAU, size $P = c \cdot M$)** from the hardware **Minimum Mapping Granularity (MMG, size $M$)**, FreeBSD manages physical frames, reservations, and page queues at granularity $P$ (e.g. 64 KiB or 256 KiB) while preserving the 4 KiB user ABI unconditionally.

---

## 2. Why FreeBSD is the Ideal Host for Tessera

While Linux PGCL (`~/src/pgcl/`) demonstrated empirical viability across 22 architectures, it collided repeatedly with Linux's 30-year accumulation of monolithic, mutable state and subtle rmap/folio concurrency races (such as Bug #143). 

FreeBSD provides a far superior structural substrate for decoupled virtual memory:

```
+-------------------------------------------------------------------------------+
|                             FREEBSD VM MODULARITY                             |
+-------------------------------------------------------------------------------+
|  Upper VM Layer (Machine-Independent)                                         |
|  - vm_map: Address space virtual spans                                        |
|  - vm_object: Anonymous, file, and device memory backings                    |
|  - vm_page: Physical memory descriptors                                       |
|  - vm_reserv: Speculative superpage reservation engine                        |
+---------------------------------------+---------------------------------------+
                                        |  Strict interface boundary
                                        v
+-------------------------------------------------------------------------------+
|  Lower VM Layer (Machine-Dependent PMAP)                                      |
|  - pmap.c: Hardware page tables (PML4, PDPT, PD, PT)                          |
|  - pv_entry: Physical-to-virtual reverse mapping lists                        |
|  - TLB Shootdown: smp_masked_invlpg() / invpcid                               |
+-------------------------------------------------------------------------------+
```

1. **Clean Architectural Firewall:** In FreeBSD, the machine-independent layer (`vm_map`, `vm_object`, `vm_page`, `vm_reserv`) is strictly separated from the machine-dependent translation layer (`pmap`). Linux, by contrast, frequently intertwines `folio`, `rmap`, and hardware PTE manipulation in `mm/memory.c`.
2. **First-Class Reservation Engine:** FreeBSD already has [`vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c) dedicated to superpage contiguity. Instead of fighting a buddy allocator and THP daemon (as in Linux), clustering directly enhances and stabilizes FreeBSD's existing reservation algorithms.
3. **Explicit PV-Entry Tracking:** FreeBSD's [`pv_entry`](file:///home/nyc/src/freebsd/amd64/include/pmap.h#L380) architecture allows embedding sub-PTE vectors directly into reverse-mapping records, closing the multi-PTE concurrency trap by construction.

---

## 3. The Core Architectural Decoupling: KAU vs. MMG

FreeBSD PGCL formalizes the separation of two quantities defined in Tessera's kickoff specification ([`tessera-verification-kickoff.md`](file:///home/nyc/src/tessera/doc/tessera-verification-kickoff.md)):

```
       Kernel Allocation Unit (KAU)             Minimum Mapping Granularity (MMG)
                 Size P                                      Size M
       ==============================              ==============================
       - struct vm_page allocation unit            - Hardware MMU page (4 KiB)
       - vm_reserv chunk unit                      - Application mmap() / munmap()
       - Page cache / swap cache unit              - Application mprotect()
       - Exactly ONE struct vm_page                - Hardware TLB translation entry

                                   P = c * M
                   (c = 1 << PAGE_MMUSHIFT, where PAGE_MMUSHIFT >= 0)
```

At `PAGE_MMUSHIFT = 4`:
- $M = 4\text{ KiB}$ (hardware MMU page on amd64 / arm64 / riscv).
- $c = 16$ (cluster factor).
- $P = 64\text{ KiB}$ (kernel allocation unit).
- A single [`struct vm_page`](file:///home/nyc/src/freebsd/vm/vm_page.h#L180) manages a 64 KiB contiguous, aligned physical frame.
- The user application sees $M = 4\text{ KiB}$ (`PAGE_SIZE` user-side, `getpagesize() = 4096`).
- When mapped to userspace, `pmap` installs a vector of 16 hardware PTEs.

---

## 4. Overcoming Navarro's Superpage Dilemma in FreeBSD

The reservation-based superpage management system authored by Navarro et al. ([`vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c)) was designed for Alpha and x86 architectures. While revolutionary, it exhibits two structural vulnerabilities that Tessera eliminates.

### 4.1 The 512:1 Assembly Ratio Collapse
On amd64, forming a 2 MiB superpage requires assembling 512 contiguous, 4 KiB base pages:
$$\text{Assembly Ratio} = \frac{2\text{ MiB}}{4\text{ KiB}} = 512$$
When physical memory becomes fragmented under long-running server workloads, finding 512 contiguous free pages is statistically improbable. `vm_reserv.c` allocates speculative reservations, but when another subsystem demands memory, partially populated reservations are broken and freed. Under pressure, the reservation system collapses, and the kernel falls back entirely to base 4 KiB pages.

**The Tessera Solution:**
Clustering absorbs the contiguity burden into the allocator quantum:
$$\text{Assembly Ratio} = c \times \frac{S}{P}$$
With $P = 64\text{ KiB}$ ($c = 16$):
$$\frac{S}{P} = \frac{2\text{ MiB}}{64\text{ KiB}} = 32$$
With $P = 256\text{ KiB}$ ($c = 64$):
$$\frac{S}{P} = \frac{2\text{ MiB}}{256\text{ KiB}} = 8$$
Instead of coordinating 512 disparate physical pages, `vm_reserv.c` coordinates **only 32 (or 8) KAUs**. The probability of assembling a 2 MiB superpage increases dramatically.

### 4.2 The Fork Preemptive Demotion Hazard
In Navarro's system, when a process calls `fork()`, all address space mappings are converted to copy-on-write (COW). If a 2 MiB superpage is mapped write-protected, a subsequent write fault to any constituent 4 KiB page would allocate a new 4 KiB frame, immediately breaking the physical contiguity of the 2 MiB region.

To avoid complex partial-break bookkeeping, Navarro's design implemented **preemptive demotion**: during `fork()`, superpages are eagerly demoted back to 512 base PTEs. Consequently, process creation destroys superpage reach across process hierarchies.

### 4.3 How Tessera Solves Both by Construction
1. **Guaranteed Small Superpages:** On hardware with dense superpage spectra (ARM64 64 KiB `contpte`, MIPS 64 KiB PageGrain), setting $P = 64\text{ KiB}$ ensures that small superpages succeed **100% of the time, by construction** ([`clustering-rationale.md`](file:///home/nyc/src/tessera/doc/clustering-rationale.md)). There is zero sub-KAU external fragmentation.
2. **Fork Contiguity Preservation:** When `fork()` arms COW, breaking COW on a page fault allocates a new KAU ($P$). Contiguity within the $P$-sized block is never shattered. Small superpages survive `fork()` without demotion!

---

## 5. Subsystem-by-Subsystem Technical Blueprint

### 5.1 Parameterization & Configuration (`sys/vm/vm_param.h`)

We introduce `CONFIG_PAGE_MMUSHIFT` into FreeBSD kernel configuration (`sys/conf/options` and [`sys/vm/vm_param.h`](file:///home/nyc/src/freebsd/vm/vm_param.h)):

```c
/* sys/vm/vm_param.h */

#ifndef PAGE_MMUSHIFT
#define PAGE_MMUSHIFT          0   /* Default: 0 = unclustered mainline behavior */
#endif

#define PAGE_MMUCOUNT          (1 << PAGE_MMUSHIFT)
#define PAGE_MMUMASK           (PAGE_MMUCOUNT - 1)

/* Hardware MMU Translation Granularity (what the CPU translation engine uses) */
#define MMUPAGE_SHIFT          12
#define MMUPAGE_SIZE           (1 << MMUPAGE_SHIFT)
#define MMUPAGE_MASK           (MMUPAGE_SIZE - 1)

/* Kernel Allocation Unit (KAU) Granularity (what the allocator and VM use) */
#undef  PAGE_SHIFT
#undef  PAGE_SIZE
#undef  PAGE_MASK

#define PAGE_SHIFT             (MMUPAGE_SHIFT + PAGE_MMUSHIFT)
#define PAGE_SIZE              (1 << PAGE_SHIFT)
#define PAGE_MASK              (PAGE_SIZE - 1)

#define mmupage_to_kau(p)      ((p) >> PAGE_MMUSHIFT)
#define kau_to_mmupage(k)      ((k) << PAGE_MMUSHIFT)
```

At `PAGE_MMUSHIFT = 0`:
- `PAGE_MMUCOUNT = 1`.
- `PAGE_SIZE = MMUPAGE_SIZE = 4096`.
- Every macro and loop compiles to a zero-overhead identity, guaranteeing 100% bit-for-bit backward compatibility with standard FreeBSD.

---

### 5.2 Physical Frame Management (`sys/vm/vm_page.h`, `vm_page.c`)

In FreeBSD, [`struct vm_page`](file:///home/nyc/src/freebsd/vm/vm_page.h#L180) represents a unit of physical memory. In FreeBSD PGCL:

1. **Metadata Scaling:** Exactly ONE [`struct vm_page`](file:///home/nyc/src/freebsd/vm/vm_page.h#L180) is allocated per KAU ($P$). On a 64 GiB server with $P = 64\text{ KiB}$, the [`vm_page_array`](file:///home/nyc/src/freebsd/vm/vm_page.c) size drops from ~1.5 GiB down to ~96 MiB—a **16× reduction in kernel metadata footprint**.
2. **Sub-Page Dirty & Valid Bitmasks:**
   [`struct vm_page`](file:///home/nyc/src/freebsd/vm/vm_page.h#L210) tracks validity and dirtiness using `vm_page_bits_t`:
   ```c
   /* In sys/vm/vm_page.h */
   #if PAGE_SIZE == 65536
   typedef uint16_t vm_page_submask_t; /* 16 bits for 16x 4KiB sub-pages */
   #elif PAGE_SIZE == 262144
   typedef uint64_t vm_page_submask_t; /* 64 bits for 64x 4KiB sub-pages */
   #endif
   ```
   The `valid` and `dirty` fields are expanded to track sub-page states accurately across partial file I/O and partial unmaps.
3. **Dirty/Referenced Aggregation (Tessera Invariant `inv5`):**
   When `vm_pageout` queries page dirtiness or referenced status, `pmap_is_modified()` computes the bitwise OR across all $c$ constituent sub-PTEs:
   $$\text{KAU}_{\text{dirty}} \iff \bigvee_{i=0}^{c-1} \text{PTE}[i]_{\text{dirty}}$$
   This is verified by [`Kau.lean`](file:///home/nyc/src/tessera/proof/Tessera/Kau.lean) (`Kau.dirty_iff`).

---

### 5.3 Superpage Reservation Management (`sys/vm/vm_reserv.h`, `vm_reserv.c`)

FreeBSD's reservation system in [`sys/vm/vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c) is updated to operate in units of KAUs:

1. **Rescaling Reservation Order:**
   Currently on amd64:
   ```c
   #define VM_LEVEL_0_ORDER      9   /* 2^9 = 512 pages = 2 MiB */
   ```
   Under PGCL:
   ```c
   #define VM_LEVEL_0_KAU_ORDER  (9 - PAGE_MMUSHIFT)
   #define VM_LEVEL_0_NKAU       (1 << VM_LEVEL_0_KAU_ORDER)
   ```
   At `PAGE_MMUSHIFT = 4`, `VM_LEVEL_0_KAU_ORDER = 5` ($2^5 = 32$ KAUs).
2. **Population Map Shrinkage:**
   The population map `popmap_t` tracks which KAUs in a reservation are populated. Instead of requiring an array of 512 bits (eight 64-bit words), a reservation needs only **32 bits (a single `uint32_t`)**.
3. **Reservation Search Acceleration:**
   Bitwise scans for vacant slots (`ffsl`, `flsl`) execute in a single CPU instruction, radically accelerating reservation allocation and reduction passes in `vm_reserv_alloc_contig()`.

---

### 5.4 Machine-Dependent Translation & PV Tracking (`sys/amd64/amd64/pmap.c`)

The machine-dependent `pmap` module ([`sys/amd64/amd64/pmap.c`](file:///home/nyc/src/freebsd/amd64/amd64/pmap.c)) undergoes the most critical adaptations:

#### 5.4.1 Sub-PTE Installation in `pmap_enter()`
When the upper VM enters a mapping for a KAU [`m`](file:///home/nyc/src/freebsd/vm/vm_page.h#L180) into a pmap at virtual address `va`:
```c
int
pmap_enter_kau(pmap_t pmap, vm_offset_t va, vm_page_t m, vm_prot_t prot,
    u_int flags, int8_t psind)
{
    /* If aligned and promotable to 2 MiB, install PDE directly */
    if (psind == 1 && ((va & PDRMASK) == 0)) {
        return pmap_enter_pde(pmap, va, m, prot, flags);
    }

    /* Otherwise, install vector of c hardware PTEs */
    pt_entry_t *pte, newpte;
    vm_paddr_t pa = VM_PAGE_TO_PHYS(m);

    for (int i = 0; i < PAGE_MMUCOUNT; i++) {
        vm_offset_t sub_va = va + (i * MMUPAGE_SIZE);
        vm_paddr_t  sub_pa = pa + (i * MMUPAGE_SIZE);
        
        pte = pmap_pte(pmap, sub_va);
        newpte = sub_pa | pg_flags;
        pte_store(pte, newpte);
    }
    
    /* Register KAU in PV list with sub-PTE mask */
    pmap_insert_pv_kau(pmap, va, m, (1 << PAGE_MMUCOUNT) - 1);
    return KERN_SUCCESS;
}
```

#### 5.4.2 PV-Entry Submask Architecture
In FreeBSD, reverse mappings are tracked via [`struct pv_entry`](file:///home/nyc/src/freebsd/amd64/include/pmap.h#L380). To support clustering without per-sub-PTE allocation overhead, we extend [`struct pv_entry`](file:///home/nyc/src/freebsd/amd64/include/pmap.h#L380):

```c
typedef struct pv_entry {
    vm_offset_t             pv_va;        /* Base virtual address of KAU */
    uint32_t                pv_submask;   /* Bitmask of active sub-PTEs (1 = mapped) */
    TAILQ_ENTRY(pv_entry)   pv_next;
} *pv_entry_t;
```

---

### 5.5 Eliminating the FreeBSD Analog of Linux Bug #143

The catastrophic bug in Linux PGCL (**Bug #143**, documented in [`to-pgcl-143-direction.md`](file:///home/nyc/src/tessera/doc/to-pgcl-143-direction.md)) occurred because Linux's order-0 folio reclaim walker skipped transiently unmapped sub-PTEs, freeing an entire cluster while constituent sub-PTEs remained active.

In FreeBSD PGCL, this failure mode is **eliminated by structural construction**:

```
+-------------------------------------------------------------------------------+
|                       PV-SUBMASK PRESERVATION INVARIANT                       |
+-------------------------------------------------------------------------------+
|  1. A pv_entry is ONLY removed from m->md.pv_list when:                       |
|        pv_entry->pv_submask == 0                                              |
|                                                                               |
|  2. A KAU vm_page_t can ONLY be freed to the physical allocator when:         |
|        TAILQ_EMPTY(&m->md.pv_list) && m->wire_count == 0                      |
+-------------------------------------------------------------------------------+
```

When partial unmapping (`munmap`) or fine-grained `mprotect` occurs on a 4 KiB sub-page:
1. `pmap_remove_pages()` clears the individual hardware PTE.
2. The corresponding bit in `pv_entry->pv_submask` is cleared via atomic `atomic_clear_32()`.
3. If `pv_submask != 0`, `pv_entry` remains securely queued on `m->md.pv_list`.
4. If page daemon reclaim (`vm_pageout`) scans `m`, it inspects `m->md.pv_list`. Because `pv_list` is non-empty, the page is recognized as active and mapped. It is **impossible** for the page daemon to free `m` while any sub-PTE exists.

This directly realizes Tessera's machine-checked Lean 4 theorems in [`GatherLedger.lean`](file:///home/nyc/src/tessera/proof/Tessera/GatherLedger.lean) and [`SingleRoot.lean`](file:///home/nyc/src/tessera/proof/Tessera/SingleRoot.lean).

---

### 5.6 Fault Handling & Fault-Around (`sys/vm/vm_fault.c`)

When a user process touches an unmapped virtual address, [`vm_fault()`](file:///home/nyc/src/freebsd/vm/vm_fault.c) is invoked:
1. **Fault-Around Coalescing:** When a fault occurs at address `va`, `vm_fault` computes the enclosing KAU boundary:
   $$\text{kau\_start} = \text{rounddown2}(va, \text{PAGE\_SIZE})$$
2. **KAU Allocation:** The page cache looks up or allocates the single [`struct vm_page`](file:///home/nyc/src/freebsd/vm/vm_page.h#L180) representing the KAU.
3. **Atomic Multi-PTE Population:** All $c$ hardware PTEs covering `[kau_start, kau_start + PAGE_SIZE)` are populated simultaneously.
4. **Result:** User space incurs **one TLB fault and one page fault per 64 KiB** instead of 16 separate faults, drastically reducing trap overhead.

---

### 5.7 User-Space ABI Preservation

Tessera's central theorem—**Milestone M3 (Refinement)** proved in [`Refinement.lean`](file:///home/nyc/src/tessera/proof/Tessera/Refinement.lean)—guarantees that clustering is completely invisible to applications.

In FreeBSD PGCL:
- `getpagesize(2)` and `sysconf(_SC_PAGESIZE)` continue to return `MMUPAGE_SIZE` (4096).
- `ELF` binary loader sets `AT_PAGESZ = 4096`.
- `mmap(2)` accepts offsets and lengths aligned to 4096.
- `mprotect(2)` can change permissions on individual 4096-byte boundaries. When this happens, `pmap` splits the uniform sub-PTE attributes, exactly satisfying Tessera's demotion invariant `inv4` ([`Split.lean`](file:///home/nyc/src/tessera/proof/Tessera/Split.lean)).

---

## 6. Multi-Architecture Strategy (amd64, arm64, riscv)

| Architecture | MMG ($M$) | Cluster Factor ($c$) | KAU ($P$) | Hardware Superpages Supported | Tessera Model Connection |
|---|---|---|---|---|---|
| **amd64** | 4 KiB | 16 | 64 KiB | 2 MiB (PDR), 1 GiB (PDPR) | Radix PT, `sfence.vma` / `invpcid` shootdown ([`shootdown_iris.v`](file:///home/nyc/src/tessera/hardware/rocq/shootdown_iris.v)) |
| **arm64** | 4 KiB | 16 | 64 KiB | **64 KiB (`contpte`)**, 2 MiB (L2 block) | VMSAv8-64 contiguous bit, `tlbi` broadcast ([`aarch64_tlb_proofs.v`](file:///home/nyc/src/tessera/hardware/rocq/aarch64_tlb_proofs.v)) |
| **riscv64**| 4 KiB | 16 | 64 KiB | **64 KiB (`Svnapot`)**, 2 MiB (Mega) | Sv39 + Svnapot extension ([`machine.sail`](file:///home/nyc/src/tessera/hardware/src/machine.sail)) |

### 6.1 The ARM64 & RISC-V Dense Superpage Advantage
On **ARM64** and **RISC-V**, the MMU hardware features small superpage entries:
- ARM64 provides the `contiguous` bit (`contpte`), aggregating 16 consecutive PTEs into a single 64 KiB TLB entry.
- RISC-V provides `Svnapot` (Naturally Aligned Power-of-Two), supporting 64 KiB TLB entries via bit encoding in the PTE.

On standard FreeBSD, `contpte` and `Svnapot` are fragile because 4 KiB pages are frequently scattered. Under FreeBSD PGCL with $P = 64\text{ KiB}$:
**Every KAU mapped to user space is automatically eligible for `contpte` / `Svnapot` promotion instantly upon installation.** TLB coverage increases by 16× with zero reservation overhead!

### 6.2 Synthetic VAX-Pressure Testing via `~/src/QEMU/`
To stress-test FreeBSD PGCL under extreme pathological memory conditions, the project utilizes the custom hardware MMU targets in **`~/src/QEMU/`**:

1. **MIPS 1 KiB PageGrain Extension (`nadia.chambers/page-grain-001`):**
   - Base page $M = 1024\text{ B}$ (**half as bad as the VAX**).
   - In standard FreeBSD, a 1 KiB page quadruples `vm_page` array size and PV-entry allocations.
   - In FreeBSD PGCL, setting $P = 64\text{ KiB}$ ($c = 64$) keeps kernel memory overhead constant while allowing the FreeBSD MIPS `pmap` to test dense $\times 4$ superpages $\{1\text{ KiB}, 4\text{ KiB}, 16\text{ KiB}, \dots\}$.
2. **Custom RISC-V Inverted MMU (`nadia.chambers/satp-custom-mmu`):**
   - Base page $M = 256\text{ B}$ (**twice as bad as the VAX**).
   - Evaluates FreeBSD's `pmap` against non-radix, Inverted Page Tables (satp modes 14/15) with $c = 256$.
   - Proves that FreeBSD PGCL can provide 256-byte micro-protection without kernel page-table or metadata collapse.

---

## 7. Verification, Conformance & Testing Strategy

```
+-------------------------------------------------------------------------------+
|                       VERIFICATION & VALIDATION PIPELINE                      |
+-------------------------------------------------------------------------------+
|  1. Formal Model Conformance                                                  |
|     - pv_submask logic conforms to Tessera GatherLedger.lean                  |
|     - pmap shootdown protocol conforms to Tessera shootdown_iris.v            |
+---------------------------------------+---------------------------------------+
                                        |
                                        v
+-------------------------------------------------------------------------------+
|  2. In-Kernel Dynamic Tripwires (KTR / PMC Tracing)                          |
|     - KTR event tracing on all pmap_enter_kau, promote, demote, remove       |
|     - Offline trace validator asserts zero illegal protocol transitions       |
+---------------------------------------+---------------------------------------+
                                        |
                                        v
+-------------------------------------------------------------------------------+
|  3. Automated Conformance Test Suites                                         |
|     - FreeBSD ATF / Kyua kernel test suite                                    |
|     - Linuxulator LTP memory management test suite (validating Linux ABI)     |
|     - Multi-threaded SMP stress workloads (fork/exec stress, swap pressure)   |
+-------------------------------------------------------------------------------+
```

1. **Protocol Tripwires:** We insert lightweight KTR (`sys/sys/ktr.h`) tracepoints into [`sys/amd64/amd64/pmap.c`](file:///home/nyc/src/freebsd/amd64/amd64/pmap.c):
   - `KTR_PMAP_UNMAP_START(va)`
   - `KTR_PMAP_PTE_CLEARED(va)`
   - `KTR_PMAP_TLB_FLUSHED(va)`
   - `KTR_PMAP_FRAME_REUSED(pa)`
   An offline Python verifier scans the ring buffer to assert that no frame is reused before `TLB_FLUSHED` completes on all CPUs, proving compliance with Tessera's $S2$ shootdown theorem.
2. **Commodity Hardware Validation:** Testing must run on bare-metal commodity multi-core hardware under heavy memory pressure and fork bombs to ensure no silent UAF or mapcount races exist.

---

## 8. Phased Implementation Roadmap

```
+-------------------------------------------------------------------------------+
|                        FREEBSD PGCL DEVELOPMENT PHASES                        |
+-------------------------------------------------------------------------------+
|  Phase 1: Foundation & Header Decoupling (Weeks 1-3)                          |
|  - Define PAGE_MMUSHIFT, MMUPAGE_SIZE, and KAU macros in sys/vm/vm_param.h    |
|  - Parameterize sys/amd64/include/param.h and vmparam.h                       |
|  - Verify standard FreeBSD builds cleanly at PAGE_MMUSHIFT = 0 (no-op baseline)|
+---------------------------------------+---------------------------------------+
                                        |
                                        v
+-------------------------------------------------------------------------------+
|  Phase 2: vm_page & vm_reserv Rescaling (Weeks 4-6)                           |
|  - Scale struct vm_page to represent KAU (P = 64 KiB)                         |
|  - Rescale VM_LEVEL_0_ORDER in sys/vm/vm_reserv.c (512 -> 32 KAUs)            |
|  - Update vm_phys.c buddy queues to operate on KAU frames                     |
+---------------------------------------+---------------------------------------+
                                        |
                                        v
+-------------------------------------------------------------------------------+
|  Phase 3: pmap & pv_entry Submask Implementation (Weeks 7-10)                 |
|  - Extend struct pv_entry with pv_submask in sys/amd64/include/pmap.h         |
|  - Implement multi-PTE loop in pmap_enter() and pmap_remove()                 |
|  - Implement honest bitwise OR in pmap_is_modified() (Invariant inv5)        |
+---------------------------------------+---------------------------------------+
                                        |
                                        v
+-------------------------------------------------------------------------------+
|  Phase 4: Fault Handling, ABI Lockdown & Stress Validation (Weeks 11-14)       |
|  - Update vm_fault.c for fault-around KAU population                          |
|  - Run Kyua test suite and Linuxulator LTP mm suite                           |
|  - Run bare-metal SMP8 stress benchmarks on commodity hardware                |
+-------------------------------------------------------------------------------+
```

---

## 9. Conclusion

FreeBSD Page Clustering (PGCL) represents the natural realization of Tessera's formal principles in a production Unix kernel. By bringing Tessera's verified virtual memory invariants to FreeBSD's clean, modular Mach-derived architecture, this port will:
- Solve the 20-year Navarro superpage assembly dilemma in [`vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c).
- Shrink kernel metadata footprint across terabyte-scale servers by up to 16×.
- Provide guaranteed, fragmentation-free small superpages for modern ARM64 and RISC-V hardware.
- Stand as an enduring demonstration that mathematically verified virtual memory principles can seamlessly cross operating system kernel lines.
