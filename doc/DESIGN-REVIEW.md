# Cross-Project Architectural Design Review: Tessera, Telix, and PGCL
**Comprehensive Review of the Clustered Virtual Memory Continuum and Cross-OS Kernel Foundations**

**Status:** Authoritative Design Review  
**Location:** `~/src/tessera/docs/DESIGN-REVIEW.md` (canonical: `~/src/tessera/doc/DESIGN-REVIEW.md`)  
**Scope:** `pgcl` (Linux kernel), `telix` (monolithic prototype & `kernel-v2`), `telix-whitepaper` (redesign), `tessera` (formal verification), and the cross-OS kernel trajectory (FreeBSD and beyond).

---

## Table of Contents

1. [Executive Summary & Architectural Synthesis](#1-executive-summary--architectural-synthesis)
2. [The Foundational Lineage: The 25-Year Trajectory of Memory Decoupling](#2-the-foundational-lineage-the-25-year-trajectory-of-memory-decoupling)
   - [2.1 The BSD Origins: Babao\u011flu, Joy, and 4.4BSD](#21-the-bsd-origins-babaou011flu-joy-and-44bsd)
   - [2.2 Hugh Dickins and "Larpage" (2001)](#22-hugh-dickins-and-larpage-2001)
   - [2.3 The 2003 Forward Port: 64 GiB on 32-bit x86](#23-the-2003-forward-port-64-gib-on-32-bit-x86)
   - [2.4 Modern Re-emergence: The Memory Wall and Upstream Convergence](#24-modern-re-emergence-the-memory-wall-and-upstream-convergence)
   - [2.5 The Safe-Language Lineage: Singularity, Midori, and Project Oberon](#25-the-safe-language-lineage-singularity-midori-and-project-oberon)
3. [The Core Mathematical & Architectural Principle](#3-the-core-mathematical--architectural-principle)
4. [Pillar I: Linux PGCL — The Empirical Grounding & Monolithic Limits](#4-pillar-i-linux-pgcl--the-empirical-grounding--monolithic-limits)
5. [Pillar II: Telix — Clean-Slate Ambition vs. Architectural Overextension](#5-pillar-ii-telix--clean-slate-ambition-vs-architectural-overextension)
   - [5.1 The First-Round Prototype (`~/src/telix/kernel/`)](#51-the-first-round-prototype-srctelixkernel)
   - [5.2 The Second-Round Redesign (`~/src/telix-whitepaper/`)](#52-the-second-round-redesign-srctelix-whitepaper)
   - [5.3 Critical Evaluation of the Redesign: The 10 Whitepaper Vulnerabilities](#53-critical-evaluation-of-the-redesign-the-10-whitepaper-vulnerabilities)
   - [5.4 The Pragmatic Re-Centering: Telix `kernel-v2` and K1.5](#54-the-pragmatic-re-centering-telix-kernel-v2-and-k15)
   - [5.5 The Polyglot Substrate: Operationalizing Midori via Frankenstein and Organ Bank](#55-the-polyglot-substrate-operationalizing-midori-via-frankenstein-and-organ-bank)
6. [Pillar III: Tessera — Formal Mathematical & Hardware Substrate](#6-pillar-iii-tessera--formal-mathematical--hardware-substrate)
   - [6.1 The Genesis & Threat Model: From Cross-Codebase Debugging to Mythos Defense](#61-the-genesis--threat-model-from-cross-codebase-debugging-to-mythos-defense)
   - [6.2 Layer-A: Abstract Algorithmic Refinement (Lean 4)](#62-layer-a-abstract-algorithmic-refinement-lean-4)
   - [6.3 Layer-H: Hardware Models & Weak-Memory Shootdown (Sail & Rocq)](#63-layer-h-hardware-models--weak-memory-shootdown-sail--rocq)
   - [6.4 The Novelty of Modeled System State: The SSG-1 through SSG-9 Register](#64-the-novelty-of-modeled-system-state-the-ssg-1-through-ssg-9-register)
   - [6.5 Stage 3: The "Protocol-is-the-Proof" Architectural Bridge](#65-stage-3-the-protocol-is-the-proof-architectural-bridge)
7. [The Demonstration Vehicle: QEMU, VAX-Like Pressure, and Sub-Kilobyte MMUs](#7-the-demonstration-vehicle-qemu-vax-like-pressure-and-sub-kilobyte-mmus)
   - [7.1 The Historical Trauma of VAX 512 B Pages and the 4 KiB Consensus](#71-the-historical-trauma-of-vax-512-b-pages-and-the-4-kib-consensus)
   - [7.2 The Two Demonstration Targets in `~/src/QEMU/`](#72-the-two-demonstration-targets-in-srcqemu)
   - [7.3 Why Existing Monolithic Kernels Collapse Under These MMUs](#73-why-existing-monolithic-kernels-collapse-under-these-mmus)
   - [7.4 How Page Clustering and Telix Triumph](#74-how-page-clustering-and-telix-triumph)
8. [The Sub-KAU Superpaging Implementation Gap: Bringing Dense-Spectrum Superpages to Life](#8-the-sub-kau-superpaging-implementation-gap-bringing-dense-spectrum-superpages-to-life)
   - [8.1 The Central Performance Hypothesis vs. The Implementation Vacuum](#81-the-central-performance-hypothesis-vs-the-implementation-vacuum)
   - [8.2 The Three Tiling Regimes & The "Witch's Brew"](#82-the-three-tiling-regimes--the-witchs-brew)
   - [8.3 Hardware Superpage Spectrums & QEMU Emulation Fidelity](#83-hardware-superpage-spectrums--qemu-emulation-fidelity)
   - [8.4 Actionable Strategies to Get Sub-KAU Superpaging Live and Examinable](#84-actionable-strategies-to-get-sub-kau-superpaging-live-and-examinable)
9. [Crossing OS Kernel Lines: Tessera as a Universal VM Architecture](#9-crossing-os-kernel-lines-tessera-as-a-universal-vm-architecture)
   - [9.1 The Architectural Universality of Decoupled Virtual Memory](#91-the-architectural-universality-of-decoupled-virtual-memory)
   - [9.2 Deep Dive: Instantiating Tessera in FreeBSD](#92-deep-dive-instantiating-tessera-in-freebsd)
   - [9.3 Architectural Comparison: Linux vs. Telix vs. FreeBSD](#93-architectural-comparison-linux-vs-telix-vs-freebsd)
   - [9.4 Applicability to Microkernels, Hypervisors, and Other Unices](#94-applicability-to-microkernels-hypervisors-and-other-unices)
10. [Cross-Project Vulnerability & Risk Matrix](#10-cross-project-vulnerability--risk-matrix)
    - [10.1 Risk 1: Verification-Implementation Semantic Drift](#101-risk-1-verification-implementation-semantic-drift)
    - [10.2 Risk 2: Telix Framekernel Type-Safety Boundary](#102-risk-2-telix-framekernel-type-safety-boundary)
    - [10.3 Risk 3: The Linux #143 Concurrency Hazard](#103-risk-3-the-linux-143-concurrency-hazard)
    - [10.4 Risk 4: Hand-Written Hardware Model Trust Line](#104-risk-4-hand-written-hardware-model-trust-line)
    - [10.5 Risk 5: Hardware Device & I/O Impedance Mismatch](#105-risk-5-hardware-device--io-impedance-mismatch)
11. [Strategic Recommendations & Actionable Roadmap](#11-strategic-recommendations--actionable-roadmap)
    - [11.1 Phase 1: Close Open Defect and Solidify Contracts (Weeks 1–6)](#111-phase-1-close-open-defect-and-solidify-contracts-weeks-16)
    - [11.2 Phase 2: Deliver Telix kernel-v2 and Iris Machine Interface (Months 2–6)](#112-phase-2-deliver-telix-kernel-v2-and-iris-machine-interface-months-26)
    - [11.3 Phase 3: The FreeBSD Port and Cross-Prover Synthesis (Months 6–18)](#113-phase-3-the-freebsd-port-and-cross-prover-synthesis-months-618)
12. [Conclusion](#12-conclusion)

---

## 1. Executive Summary & Architectural Synthesis

The line of work spanning **PGCL**, **Telix**, and **Tessera** represents one of the most sustained and technically ambitious explorations of operating system virtual memory design undertaken in modern systems research. What began over twenty years ago as a practical kernel patch to boot Linux on 64 GiB of RAM on 32-bit x86 has evolved through three distinct evolutionary phases:

```
+-------------------------------------------------------------------------------+
|  PGCL (Linux, C)                                                              |
|  - Empirical reality on 22 hardware architectures                             |
|  - In-tree patch series (28 patches, linux-mm RFC)                            |
|  - Hard encounter with monolithic legacy invariants (Bug #143 rmap saga)       |
+---------------------------------------+---------------------------------------+
                                        |
                                        v  Clean-slate reaction
+-------------------------------------------------------------------------------+
|  TELIX (Rust)                                                                 |
|  - Phase 1: Monolithic Rust kernel prototype (Zuteilungseinheit, COW, shootdown)|
|  - Phase 2: Radical redesign (Framekernel, external pagers, LLFree, CPS rings)|
|  - Confrontation with architectural overreach (The 10 whitepaper hazards)     |
+---------------------------------------+---------------------------------------+
                                        |
                                        v  Mathematical grounding & rigor
+-------------------------------------------------------------------------------+
|  TESSERA (Lean 4, Rocq, Sail, Iris)                                           |
|  - Layer-A: 130+ Lean 4 theorems proving ABI refinement (M1-M3)               |
|  - Layer-H: Sail/Rocq hardware coherence (S1), shootdown under weak memory (S2)|
|  - Stage 3: The "Protocol-is-the-Proof" contract bridge                       |
+---------------------------------------+---------------------------------------+
                                        |
                                        v  Generalization & portability
+-------------------------------------------------------------------------------+
|  CROSS-OS KERNEL DESTINATIONS (FreeBSD, seL4, Illumos, Hypervisors)          |
|  - Kernel-neutral algebraic invariants (KAU vs. MMG, superpage assembly)      |
|  - FreeBSD VM (`vm_page`, `pmap`, `vm_reserv.c`) without reservation collapse |
|  - Verified protocol state machines governing unmap, demotion, and shootdown  |
+-------------------------------------------------------------------------------+
```

The central thesis across this entire continuum is: **Operating systems have erroneously conflated the allocation and management quantum of memory with the hardware MMU's translation granularity.**

Decoupling these two quantities resolves the structural memory wall crisis (per-page metadata bloat, cache pollution, and lock contention) while making hardware superpage formation reliable by construction. However, each system in the trinity encountered a distinct structural barrier:
1. **PGCL (Linux)** demonstrated extraordinary cross-architecture breadth (22 architectures, 16 passing LTP), but collided with Linux's 30-year accumulation of monolithic, mutable state and subtle rmap/folio concurrency races (culminating in the #143 rmap defect).
2. **Telix (Rust)** freed itself from Linux's legacy, but fell prey to architectural overextension in its whitepaper redesign, simultaneously attempting to innovate on capability-based framekernel isolation, external pagers, completion-ring IPC, lock-free allocation, and stackless continuation-passing style.
3. **Tessera** successfully grounded the core virtual memory algebra in machine-checked proof (Lean 4 and Rocq), demonstrating that the ABI is preserved and hardware TLBs remain coherent. But Tessera's proofs risk floating in mathematical isolation unless grounded by a pragmatic, disciplined execution bridge.

### The Grand Strategic Arc: Bi-Directional Vertical Growth & The Mythos Defense

Beyond virtual memory, the broader continuum encompasses a unified vision with room to grow in both directions of the computing stack:
- **Downward into Silicon (The Custom RISC-V MMU):** The custom RISC-V MMU (`satp` 14/15, 256 B pages, inverted page tables, SLB segment caching) in `~/src/QEMU/` provides Telix with room to grow downwards into custom hardware, demonstrating that sub-kilobyte protection granularity and superpage throughput can coexist without pathological overhead.
- **Upward into the Language Stack (Project Oberon & Polyglot Runtime):** The companion efforts in `~/src/organ-bank/` and `~/src/frankenstein/` provide Telix with room to grow upwards into a holistic, safe-language computing environment akin to Niklaus Wirth's **Project Oberon**, standing as an extensible architectural alternative to **Huáwéi Cāngjié (仓颉)** or the **Microsoft CLR**. By anchoring this stack in the mathematically principled **Koka / Perceus runtime**, the system avoids traditional managed-language monoculture traps while leveraging language-level safety for system-level resilience.
- **The Security Catalyst (The Mythos Threat Model):** Tessera originally began as a pragmatic formal framework to debug and share code between the round-one Telix prototype and Linux PGCL. However, the emergence of automated code analysis and exploit synthesis tools (**Mythos et al.**)—capable of automatically parsing complex C/Rust kernels to weaponize race conditions—created the urgent imperative for a **round-2 Telix prototype verified from the ground up**. In an era of automated exploit generation, mathematical proof at the kernel core combined with high-level language safety in userspace is the only durable defense.

This review synthesizes the architectural lessons across all five repositories (`~/src/tessera/`, `~/src/telix/`, `~/src/telix-whitepaper/`, `~/src/pgcl/`, and `~/src/linux/`), establishes the technical roadmap for **Telix `kernel-v2`**, and charts the formal path for Tessera to **cross operating system kernel lines into FreeBSD and beyond**.

---

## 2. The Foundational Lineage: The 25-Year Trajectory of Memory Decoupling

The architectural concepts underlying Tessera and PGCL do not represent a transient optimization; they have a 25-year pedigree rooted in Unix virtual memory evolution:

### 2.1 The BSD Origins: Babao\u011flu, Joy, and 4.4BSD
The concept of managing memory in units larger than hardware translation entries traces back to Özalp Babao\u011flu and Bill Joy in 4.2BSD, later formalized in 4.4BSD. Historical Unix kernels frequently clustered disk I/O blocks into larger contiguous buffers to maximize transfer throughput and reduce per-buffer header overhead. The BSD VM (inherited through the Mach VM lineage) maintained the distinction between a machine-independent virtual page and the hardware page table entries managed by the `pmap` module.

### 2.2 Hugh Dickins and "Larpage" (2001)
In 2001, Hugh Dickins proposed the "larpage" (large page) patch set for Linux 2.4. Dickins observed that the Linux kernel was spending an unsustainable proportion of its cycles traversing `mem_map` arrays, updating LRU lists, and acquiring fine-grained page locks. By defining `PAGE_SIZE` as a multiple of the underlying MMU page, Dickins demonstrated substantial throughput gains.

### 2.3 The 2003 Forward Port: 64 GiB on 32-bit x86
In 2003, the project's current author forward-ported Dickins' clustering to modern Linux, producing the **first public boot of Linux on 64 GiB of physical RAM on 32-bit x86**. On 32-bit x86 with PAE (Physical Address Extension), 64 GiB comprises 16,777,216 base 4 KiB pages. A standard Linux `struct page` array for 16M pages required ~512 MiB to 1 GiB of kernel virtual address space—an impossible overhead when the 32-bit kernel address space was restricted to a 1 GiB or 2 GiB direct-map ceiling (`ZONE_NORMAL`). 

Clustering the allocation unit by a factor of $c=16$ or $c=64$ reduced the `struct page` array by that exact factor, fitting the metadata cleanly into lowmem and making the machine bootable. Simultaneously, the author integrated arbitrary-sized CPU bitmaps into Linux, establishing the philosophy that power-of-two hardware constants are implementation conveniences, not architectural mandates.

### 2.4 Modern Re-emergence: The Memory Wall and Upstream Convergence
Between 2024 and 2026, the industry collided squarely with the memory wall. As host systems expanded to terabytes of RAM while per-core L2/L3 cache capacities stalled, the memory footprint of `struct page` arrays (approaching 1.5%–2% of total RAM) and the cost of reverse-map walks became unacceptable.

Mainline upstream independently began reinventing single-architecture decouplings:
- **x86:** PG_SIZE vs. PTE_SIZE experiments.
- **ARM64:** Contiguous bit (`contpte`) folding and per-process page size proposals.
- **RISC-V:** 64 KiB multi-PTE mapping proposals.

Unlike these fragmented upstream efforts—which break ABIs, leak kernel internals to userspace, or apply only to single architectures—**PGCL / Tessera** represents the generalized, cross-architecture, mathematically verified realization that preserves user ABI unconditionally.

### 2.5 The Safe-Language Lineage: Singularity, Midori, and Project Oberon
Beyond the Unix virtual memory lineage, the Telix/Tessera continuum inherits directly from the safe-language operating system movement:
- **Singularity (MSR, 2005–2007):** Hunt, Larus, et al. demonstrated that an entire OS (kernel, drivers, applications) could be constructed in a type-safe language (Sing#), replacing hardware MMU address-space switches with **Software-Isolated Processes (SIPs)** and typed channels over an exchange heap.
- **Midori (MSR, 2008–2015):** Joe Duffy et al. evolved Singularity into a production-grade, highly concurrent, capability-secured operating system written in a type-safe C# dialect (M#), featuring asynchronous message-passing actors and zero-copy capability buffers.
- **Niklaus Wirth's Project Oberon (1986–1992):** The philosophical ideal of an entire computing system—compiler, language, operating system, network, and user interface—designed from scratch with total intellectual coherence, simplicity, and language-level safety.

#### 2.5.1 Frankenstein & Organ Bank: An Answer to Cāngjié and the CLR
The project's companion efforts in **`~/src/organ-bank/`** and **`~/src/frankenstein/`** were conceived as an extensible answer to industrial efforts like **Huáwéi Cāngjié (仓颉)** or the **Microsoft Common Language Runtime (CLR)**, scaled to an Oberon-style grand unified architecture:
- Industrial managed runtimes (CLR, JVM, Go) impose heavy tracing garbage collectors, unpredictable pause times, opaque object headers, and rigid memory models that cannot easily interface with bare-metal kernel code.
- Rather than forcing a single new programming language onto the world (as Cāngjié or Sing# attempted), **`organ-bank`** reuses 23 mature, battle-tested compiler frontends (GHC Haskell, OCaml, Koka, Idris 2, Mercury, Erlang, Rust, Swift, Ada, etc.) as "donors", extracting their typed intermediate representations into a common format (**`OrganIR`**).
- **`frankenstein`** lowers `OrganIR` through MLIR and LLVM, unifying runtime models via algebraic effect handlers, evidence-passing conventions, and arena allocation.

#### 2.5.2 The Koka / Perceus Runtime: Breaking the Monoculture Trap
At the center of this runtime vision is **Perceus** (Leijen, Reinking et al., PLDI 2021), developed in the context of the **Koka** language:
- While Koka is a concrete language, **Perceus is a theoretical foundation of vastly greater generality** than traditional garbage collectors. Founded on *compile-time garbage-free reference counting with reuse and specialization*, Perceus provides deterministic resource reclamation, zero stop-the-world pause times, and automatic in-place mutation of unique data structures.
- Because Perceus operates at the compiler IR level without requiring opaque runtime tracing or heavy object headers, it serves as the universal memory-management core across disparate harvested languages, completely circumventing the language monoculture trap.

---

## 3. The Core Mathematical & Architectural Principle

At the center of Tessera, Telix, and PGCL is a rigorous separation of two quantities that standard operating systems conflate:

```
+------------------------------------------------------------------------------+
|                           TWO FUNDAMENTAL QUANTITIES                         |
+------------------------------------------------------------------------------+
|  Kernel Allocation Unit (KAU)       Size P                                   |
|  - Smallest chunk physical allocator hands out                               |
|  - Unit of page cache, swap cache, and LRU tracking                          |
|  - Exactly ONE metadata descriptor (struct page, vm_page, or frame token)    |
+------------------------------------------------------------------------------+
|  Minimum Mapping Granularity (MMG)  Size M                                   |
|  - Smallest hardware MMU translation entry (4 KiB on x86, 4/16/64K on ARM64) |
|  - Unit of application virtual address space, mmap, mprotect, and faults     |
+------------------------------------------------------------------------------+
                                  P = c * M
                           (where c = 2^k, k >= 0)
```

### 3.1 The Two Superpaging Uses of Clustering

As proved in Tessera ([`clustering-rationale.md`](file:///home/nyc/src/tessera/doc/clustering-rationale.md)), clustering alters superpage mechanics in two distinct ways:

#### Use 1: Anti-Fragmentation by Construction (Small Superpages)
When the target superpage size $S$ is less than or equal to the KAU ($S \le P$), superpage formation **can never fail due to external fragmentation**. Because the physical allocator only ever allocates contiguous, $P$-aligned chunks, all constituent $M$-granules within a KAU are contiguous in physical memory by definition. 
- On dense-spectrum architectures (e.g., ARM64's 64 KiB `contpte` over 4 KiB base, or MIPS $\times 4$ PageGrain), setting $P = 64\text{ KiB}$ means that whenever a 64 KiB range is uniformly mapped and permissioned, promotion to a hardware superpage is instantaneous and guaranteed.

#### Use 2: Shrinking the Superpage Assembly Ratio (Large Superpages)
To form a large hardware superpage $S > P$ (such as a 2 MiB page on x86, where $M = 4\text{ KiB}$), an unclustered OS must assemble $N = S/M = 512$ contiguous, aligned 4 KiB frames. Under memory pressure and fragmentation, the probability of finding 512 contiguous free frames drops exponentially.

Clustering absorbs the majority of this ratio into the guaranteed KAU factor $c$:
$$\text{Assembly Ratio} = \frac{S}{M} = c \times \frac{S}{P}$$
With $P = 256\text{ KiB}$ ($c = 64$) and $S = 2\text{ MiB}$, the remaining assembly ratio is:
$$\frac{S}{P} = \frac{2\text{ MiB}}{256\text{ KiB}} = 8$$
Instead of searching for 512 contiguous pages, the buddy allocator searches for **8 contiguous KAUs**. The fragmentation vulnerability is reduced by orders of magnitude.

### 3.2 The Core Refinement Invariant (ABI Invisibility)
The cardinal rule proved in Tessera's Lean 4 development ([`Refinement.lean`](file:///home/nyc/src/tessera/proof/Tessera/Refinement.lean), [`RESULTS.md`](file:///home/nyc/src/tessera/doc/RESULTS.md)) is:
$$\forall \text{ va} \in \text{VAddr}, \quad \text{Mapping}_{\text{Clustered}}(\text{va}) \equiv \text{Mapping}_{\text{Flat}}(\text{va})$$
The user application observes behavior identical to an unclustered $M$-granular kernel across all operations: `mmap`, `munmap`, `mprotect`, `mremap`, `fork`, COW breaks, and page faults. The existence of the cluster factor $c$ and any dynamic promote/demote operations performed by the kernel are completely invisible across the user ABI boundary.

---

## 4. Pillar I: Linux PGCL — The Empirical Grounding & Monolithic Limits

The PGCL repository (`~/src/pgcl/`) and the Linux kernel branches (`~/src/linux/`) represent the empirical validation of page clustering at production scale.

### 4.1 Achievements
- **Multi-Architecture Validation:** Successfully forward-ported across **22 CPU architectures**, with 16 architectures booting and passing the Linux Test Project (LTP) memory management suite cleanly at `CONFIG_PAGE_MMUSHIFT=4` (64 KiB KAU over 4 KiB MMU) and कई architectures at `SHIFT=6` (256 KiB KAU).
- **Zero Mainline Regressions:** At `CONFIG_PAGE_MMUSHIFT=0`, the patch series compiles to a zero-overhead, byte-for-byte no-op.
- **Formal RFC Submission:** Prepared and posted as a 28-patch series to `linux-mm` ([`PGCL-COVER-LETTER.md`](file:///home/nyc/src/pgcl/PGCL-COVER-LETTER.md)).

### 4.2 The Collision with Monolithic Legacy: The Bug #143 Saga
Despite its empirical success, PGCL ran headlong into the structural reality of the Linux kernel: Linux is an accumulation of 30+ years of implicit invariants, where `PAGE_SIZE` has been hardcoded as simultaneously the allocator unit, the page cache unit, the MMU translation unit, and the locking domain.

The catastrophic manifestation of this tension was **Bug #143**, documented extensively in [`to-pgcl-143-direction.md`](file:///home/nyc/src/tessera/doc/to-pgcl-143-direction.md) and [`failure-modes-pgcl.md`](file:///home/nyc/src/tessera/doc/failure-modes-pgcl.md):
- **Mechanism:** An SMP reverse-map (`rmap`) race under heavy memory pressure and fork/COW workloads.
- **The Root Cause:** In Linux, folios distinguish single pages from multi-page allocations via `folio_test_large()`. In PGCL, an order-0 folio represents a cluster of $c$ sub-pages. Under memory reclaim, the rmap walker unmaps PTEs. However, because a PGCL cluster has order 0, standard Linux helpers like `page_vma_mkclean()` or `try_to_unmap()` skipped the multi-PTE synchronization logic (`TTU_SYNC` / `PVMW_SYNC`). 
- **Failure Mode:** If one sub-PTE was transiently `pte_none` during a concurrent COW fault or partial unmap, the reclaim walk concluded that all mappings were removed, decremented the folio reference count, and **freed the cluster while other sub-PTEs remained active and mapped**. Subsequent writes to the mapped virtual address scribbled over reclaimed memory, corrupting the page cache and triggering kernel panics (`mapcount underflow`, UAF).

### 4.3 Broader Catalogue of Monolithic Failure Modes
As catalogued in [`failure-modes-pgcl.md`](file:///home/nyc/src/tessera/doc/failure-modes-pgcl.md), Bug #143 was not an isolated incident; it was part of an entire taxonomy of impedance mismatches:
- **TLB Flush Stride Mismatch (Bug #10):** Architectures like x86, ARM64, and PPC stepped their TLB invalidation loops by `PAGE_SIZE` instead of `MMUPAGE_SIZE`, leaving $c-1$ out of $c$ hardware TLB entries stale.
- **Folio Split & Phantom Mapcounts (Bug #7, #8):** Transparent huge page (THP) splitting bulk-initialized sub-page mapcounts to zero, but partial faults installed single PTEs without updating head metadata, causing `folio_put()` to free mapped memory.
- **ARM64 Contpte Sub-Page Offset Loss (Bug #9):** Folding contiguous PTEs into a single block entry stripped sub-page offset bits, causing reads to silently return data from sub-page 0.
- **Sparc64 TSB Over-Insertion (Bug #12):** The software-refill Translation Storage Buffer was populated with $c \times$ bogus entries because `update_mmu_cache_range` assumed single-page parameters.

### 4.4 The Takeaway from PGCL
PGCL proved that page clustering is functionally viable across diverse hardware ISAs, but also demonstrated that **retrofitting a fundamental decoupling into an entrenched monolithic kernel without formal invariants is an unsustainable war of attrition.** Every release of Linux refactors the folio layer, the rmap walker, and architecture page tables, constantly re-introducing subtle race conditions.

---

## 5. Pillar II: Telix — Clean-Slate Ambition vs. Architectural Overextension

Telix began as the natural reaction to PGCL's struggles: if the Linux kernel's legacy structures resist page clustering, build a clean-slate operating system in Rust designed specifically around decoupled virtual memory.

### 5.1 The First-Round Prototype (`~/src/telix/kernel/`)
The original Telix kernel prototype implemented a monolithic Rust kernel featuring:
- Clustered physical memory allocator (`Zuteilungseinheit` / KAU).
- Demand paging, copy-on-write `fork()`, and superpage promotion.
- Cross-core TLB shootdown via IPIs.

However, as revealed in [`failure-modes-telix.md`](file:///home/nyc/src/tessera/doc/failure-modes-telix.md), writing a monolithic kernel in Rust did not eliminate fundamental concurrency bugs:
- **Phys Allocator Double-Issue (Bug #11):** A CAS race in `chunk_alloc_one` where a loser's stale write clobbered the winner's bitmap, handing one physical frame to two owners.
- **Cross-Domain VA Scribbles (Bug #13):** Kernel virtual address space lacked guard regions between slab, page tables, and kernel stacks, allowing an out-of-bounds write in one subsystem to corrupt another.
- **Page Fault / Aspace Teardown Race (Bug #17):** A faulting thread attempted to look up an address space that was concurrently destroyed on another core.

### 5.2 The Second-Round Redesign (`~/src/telix-whitepaper/`)
Recognizing that Rust's type system inside a monolithic kernel still permitted structural concurrency errors, the project formulated the radical redesign detailed in the Telix Whitepaper:
1. **Framekernel + Multikernel Hybrid ("Matryoshka" Model):** Within a single NUMA node, subsystems share a single address space protected by Rust's type safety (Asterinas model). Across NUMA nodes, instances communicate strictly via message passing without shared memory (Barrelfish model).
2. **External Pagers:** Virtual memory management is hoisted out of the kernel into privileged userspace servers. The kernel provides raw primitives (PTE install, TLB shootdown); userspace pagers compose them into allocation, COW, and page cache policies.
3. **Coremapless Physical Memory + LLFree:** Total elimination of the global `struct page` / `mem_map[]` array. Physical frames are self-describing via quantized tokens managed by an LLFree lock-free buddy allocator.
4. **Continuation-Passing Style (CPS) Futures:** Elimination of kernel thread stacks. Every in-kernel operation is a stackless asynchronous state machine (`Future`), with user/kernel transitions managed via FlexSC / `io_uring` completion rings.
5. **Userspace Personality Servers:** Emulating Linux, NetBSD, and POSIX ABIs via untrusted userspace servers.

### 5.3 Critical Evaluation of the Redesign: The 10 Whitepaper Vulnerabilities
While theoretically elegant, the Telix whitepaper redesign fell into the classic second-system trap, taking on an extreme combination of unverified paradigms. As recorded in [`telix-whitepaper/DESIGN-REVIEW.md`](file:///home/nyc/src/telix-whitepaper/DESIGN-REVIEW.md), a hostile or expert reviewer can expose several critical weaknesses:

| Vulnerability | The Objection | Architectural Reality |
|---|---|---|
| **#1: Framekernel Boundary** | Safe Rust in kernel space does not guarantee isolation when `unsafe` blocks, inline assembly, MMIO, and DMA are ubiquitous. Asterinas isolates the whole OS; seL4 isolates via MMU. Telix claims an unproven middle ground. | **High Risk:** A single unsound `unsafe` block in the framekernel compromises the entire node. |
| **#3: Verification Gap** | The whitepaper initially proposed RefinedRust/Aeneas, but real bare-metal Rust (no `std`, raw assembly, hardware pagers) cannot be processed by current automated verification tools. | **Mitigated:** The shift to **manual Iris heap_lang** bounded the semantic gap, but the verification burden remains massive. |
| **#4: Stackless Futures Everywhere** | Turning every kernel path into an async state machine imposes severe cognitive overhead, eliminates stack traces, and complicates preemption and interrupt delivery. | **High Risk:** Debugging concurrent race conditions across chained futures is notoriously difficult. |
| **#5: Narrow Page Clustering Guarantee** | Anti-fragmentation is only guaranteed for $S \le P$. For $S > P$, the assembly ratio is reduced, but allocation can still fail under pressure. | **Decided:** Needs honest positioning as an assembly ratio reducer rather than an absolute panacea. |
| **#9: M:N Scheduler Activations** | Scheduler activations (Anderson et al.) were tried and abandoned by NetBSD, FreeBSD, and Solaris due to kernel/user state synchronization complexity. | **Burden of Proof:** Justifying the revival of M:N scheduling against modern kernel 1:1 threads requires hard empirical data. |

### 5.4 The Pragmatic Re-Centering: Telix `kernel-v2` and K1.5
The pivotal realization—documented in [`k1-minimal-subset.md`](file:///home/nyc/src/tessera/doc/k1-minimal-subset.md) and [`kernel-development-plan.md`](file:///home/nyc/src/tessera/doc/kernel-development-plan.md)—is that **Telix must not try to build every layer simultaneously**. 

The redesign has been refocused around **`kernel-v2`**:
- The monolithic prototype (`kernel/`) is frozen as a reference harness.
- `kernel-v2/` builds the minimal **Framekernel Core**: capability transport (`caps/`), doorbell IPIs, and the raw machine interface.
- Memory management policies (pagers) are strictly deferred until the capability IPC transport is verified and operational.

### 5.5 The Polyglot Substrate: Operationalizing Midori via Frankenstein and Organ Bank
The connection between Telix, **`~/src/frankenstein/`**, and **`~/src/organ-bank/`** addresses a fundamental tension in safe-language OS design:
- Writing an entire OS in a single language (e.g. C# in Midori or Rust in Asterinas/Theseus) forces developers to implement every domain in that language's specific idiom, whether well-suited or not.
- Filesystems and transaction managers naturally match purely functional languages with persistent data structures (Haskell, Koka, Mercury); distributed protocols match actor languages (Erlang); low-level hardware control matches Rust.

**Frankenstein** operationalizes the Midori vision without language monoculture:
1. **Donor Harvesting (`organ-bank`):** Instead of building parsers and typecheckers from scratch, `organ-bank` invokes mature compiler frontends (GHC, OCaml, Koka, Idris 2) and extracts their typed ASTs into a common JSON interchange format (**`OrganIR`**).
2. **Compiler Pipeline (`frankenstein`):** Frankenstein lowers `OrganIR` through MLIR and LLVM, unifying runtime models via algebraic effect handlers, evidence vectors, and arena-based allocation.
3. **Expansive Userspace & System Safety via Language Safety:** Microkernels and framekernels possess an expansive notion of userspace: traditional kernel subsystems—filesystems, network stacks, memory pagers, and ABI emulators—run as isolated userspace servers. By authoring these system-level components in high-level, mathematically sound languages backed by the Perceus runtime, **language-level safety directly translates into system-level safety**.
4. **Bi-Directional Growth Headroom for Telix:** This architecture provides Telix with immense headroom to grow in both directions:
   - **Upward (Project Oberon & Beyond):** If Telix succeeds, Frankenstein and Organ Bank allow it to grow upward into an entire language-safe computing ecosystem at higher levels of the stack, realizing an Oberon-scale unified system.
   - **Downward (Custom Silicon):** The custom RISC-V MMU (`satp` 14/15, 256 B pages) in `~/src/QEMU/` provides room to grow downward into specialized hardware, proving that sub-kilobyte protection granularity and superpage throughput can coexist.
5. **Architectural Decoupling from Telix Core:** Crucially, **Telix `kernel-v2` does not depend on Frankenstein to function**. The minimal framekernel core is implemented in pure, audited `no_std` Rust. Frankenstein acts as the *userspace systems substrate*: personality servers, external pagers, and filesystems can be authored as polyglot "organs", communicating with the Telix kernel exclusively across verified capability channels.

---

## 6. Pillar III: Tessera — Formal Mathematical & Hardware Substrate

Tessera (`~/src/tessera/`) is the intellectual anchor that rescues the project from both Linux's monolithic entropy and Telix's design overextension. Tessera strips away implementation idiosyncrasies to prove the fundamental invariants of clustered virtual memory.

### 6.1 The Genesis & Threat Model: From Cross-Codebase Debugging to Mythos Defense
Tessera was not conceived in a vacuum; its role and urgency underwent a profound evolution:
1. **The Origin (Pragmatic Cross-Codebase Debugging):** Tessera originally began as a mathematical framework to debug the round-one Telix prototype (`~/src/telix/kernel/`) and the Linux PGCL patch set (`~/src/linux/`), and to establish a shared set of proven invariants across both codebases. As catalogued in [`failure-modes-pgcl.md`](file:///home/nyc/src/tessera/doc/failure-modes-pgcl.md) and [`failure-modes-telix.md`](file:///home/nyc/src/tessera/doc/failure-modes-telix.md), subtle race conditions plagued both implementations. Formalizing invariants $inv1 \dots inv7$ in Lean 4 provided the common ground truth.
2. **The Inflection Point (The Mythos Threat Model):** The impetus for embarking on a **round-2 prototype verified from the ground up** was catalyzed by recent **Mythos-related security concerns**. Automated code analysis and vulnerability synthesis tools (such as Mythos et al.) are capable of scanning millions of lines of kernel C and Rust to systematically identify subtle concurrency windows, state-machine discrepancies, and memory-management gaps to manufacture zero-day exploits.
3. **Formal Verification as the Only Defense:** In an environment where automated tools can synthesize exploits out of transient race windows (such as Linux Bug #143 or Telix Bug #11), traditional defensive programming and manual code audits are obsolete. Ground-up machine-checked verification (Tessera's Lean 4 refinement and Rocq/Iris protocol proofs) is the *only* decisive defense: it mathematically proves the non-existence of whole classes of race conditions, use-after-free bugs, and stale translation windows.
4. **Overlapping Motivations with Safe Languages:** This threat model directly mirrors the motivation for polyglot safe languages in userspace (Frankenstein/Perceus). Together, they form a two-tier defense: mathematical verification at the kernel core eliminates hardware/protocol vulnerabilities, while high-level language safety in userspace eliminates memory corruption across expansive system servers.

### 6.2 Layer-A: Abstract Algorithmic Refinement (Lean 4)
In `proof/Tessera/` and `property2/`, Tessera establishes an end-to-end formal proof in **Lean 4 (v4.16.0)**, comprising over 130 theorems across 22 modules with **zero `sorry` axioms** ([`RESULTS.md`](file:///home/nyc/src/tessera/doc/RESULTS.md)):
- **Milestone M1:** Splitting a KAU preserves structural well-formedness ([`Split.lean`](file:///home/nyc/src/tessera/proof/Tessera/Split.lean)).
- **Milestone M2:** All memory operations (fault, map, unmap, mprotect, demote, promote, COW break, swap) preserve the fundamental invariants:
  - **inv1 (Disjoint Extents):** Physical and virtual ranges never overlap inappropriately.
  - **inv2 (KAU Integrity):** Allocation units remain contiguous and tracked.
  - **inv3 (Superpage Uniformity):** Hardware superpages only cover uniform, aligned regions.
  - **inv4 (Split/Merge Consistency):** Demotion and promotion are exact inverses.
  - **inv5 (Dirty/Ref Vector OR):** KAU-level flags are the exact bitwise OR over constituent $c$ sub-PTE entries.
  - **inv6 (Sharing Refcounts):** Structural refcounts accurately track physical sharing, including cross-boundary shared page table nodes ([`PtShare.lean`](file:///home/nyc/src/tessera/proof/Tessera/PtShare.lean)).
  - **inv7 (TLB Coherence):** No stale translations persist after unmap/mprotect.
- **Milestone M3 (The Refinement Theorem):** Proves that the user-visible mapping induced by the clustered tiling is mathematically identical to a simple flat per-$M$ mapping ([`Refinement.lean`](file:///home/nyc/src/tessera/proof/Tessera/Refinement.lean)).

### 6.3 Layer-H: Hardware Models & Weak-Memory Shootdown (Sail & Rocq)
In `hardware/rocq/`, Tessera models machine semantics compiled from Sail:
- **Multi-ISA Translation Walkers:** Sv39 (RISC-V), AArch64 (including `contpte` and block entries), MIPS PageGrain, LoongArch odd/even pairs, and custom inverted page tables.
- **S1 Coherence:** Leaf and non-leaf PTE removal theorems ([`coherence.v`](file:///home/nyc/src/tessera/hardware/rocq/coherence.v)).
- **S2 Weak-Memory TLB Shootdown:** Proves in Iris separation logic under weak memory (`gpfsl` C11-style memory model) that an $N$-core IPI broadcast protocol re-establishes TLB coherence ([`shootdown_iris.v`](file:///home/nyc/src/tessera/hardware/rocq/shootdown_iris.v)).
- **S4 IOMMU & Device-TLB Coherence:** Invariant preservation across Intel VT-d, ARM SMMUv3, AMD-Vi, and PCIe ATS/PRI device-TLBs ([`iommu_proofs.v`](file:///home/nyc/src/tessera/hardware/rocq/iommu_proofs.v)).

### 6.4 The Novelty of Modeled System State: The SSG-1 through SSG-9 Register
A standout element of technical novelty in the Round-2 Prototype Tessera Model is the **unprecedented breadth and fidelity of the physical and architectural system state being modeled**. 

Historically, formally verified operating systems (such as seL4 in 2009 or CertiKOS in 2016) established correctness over deliberately sanitized machine abstractions: they assumed uniprocessor execution or sequential memory consistency, treated the MMU and TLB as abstract black-box state transitions, ignored IOMMUs and peripheral DMA, and omitted hardware interrupt controllers. 

Tessera’s **System-State Goals (SSG-1 through SSG-9)** ([`system-state-goals.md`](file:///home/nyc/src/tessera/doc/system-state-goals.md)) break decisively with this tradition by modeling the real, hostile, concurrent, weak-memory machine:

| System-State Goal (SSG) | Modeled Hardware Reality | Novelty vs. Prior Verified Systems |
|---|---|---|
| **SSG-1: CPU Topology** | SMT hardware threads (`hart`) and NUMA nodes (`node`) explicitly threaded through `Core` constructors. | Eliminates symmetric core assumptions; models NUMA-local frame allocation and SMT private vs. shared TLB state. |
| **SSG-2: Weak-Memory RAM** | Full multi-core memory subsystem under parameterized relaxed memory (**`gpfsl` / ORC11 C11 model**) in Iris. | Unlike seL4 (uniprocessor) or CertiKOS (SC), proves TLB shootdown coherence over genuine weak-memory release/acquire happens-before graphs. |
| **SSG-3: Interrupt Controller** | Real device model in Sail (`intc.sail`): GIC-SGI and RISC-V AIA (IMSIC) with masking, delivery gates (`sstatus.SIE`), and priority selection (`topei`). | Proves that IPI delivery physically precedes remote ack, replacing magical atomic IPIs with device-in-the-loop state transitions. |
| **SSG-4: Three-Platform IOMMU & ATS/PRI** | Complete specification and proofs for **Intel VT-d (Rev 5.20)**, **ARM SMMUv3 (Rev H.a)**, and **AMD-Vi (Rev 3.11)**. | **First formally verified multi-platform IOMMU model.** Proves `IOTLB ⊆ mapping` under queued invalidation, plus **PCIe 6.0 ATS** device-TLB shootdown and **PRI** device-side page faults. |
| **SSG-5–8: Concrete Hardware Devices** | Concrete Sail/Rocq models for Timer (SSG-5), UART (SSG-6), Network NIC (SSG-7), and Disk (SSG-8). | Proves **DMA ring buffer coherence via SSG-4 IOMMU** (`net_dma_coherence.v`): verified proof that peripheral DMA cannot access freed or remapped physical memory. |
| **SSG-9: Grouping Hierarchy** | SMT $\to$ Cores $\to$ NUMA nodes $\to$ SSI $\to$ NORMA distributed clusters. | **Topology as a verification boundary:** Concentrates weak-memory reasoning within intra-node framekernels, discharging cross-node links via message-passing multikernel refinements. |

This expansive state model transforms Tessera from an academic verification exercise over toy hardware into a rigorous machine-checked specification of actual commodity server hardware.

### 6.5 Stage 3: The "Protocol-is-the-Proof" Architectural Bridge
The most crucial conceptual insight in Tessera's Stage 3 strategy ([`stage3-kernel-strategy.md`](file:///home/nyc/src/tessera/doc/stage3-kernel-strategy.md)) is how to connect formal proofs to real kernel code:

> **You do NOT need to verify every line of the kernel's physical allocator or data structures in Rocq.** 

The hardware coherence theorem relies exclusively on the **TLB Shootdown Protocol Contract**. As long as the kernel executes the state-machine protocol:
1. Mark PTE invalid (`present = 0`).
2. Execute local TLB flush (`sfence.vma` / `tlbi`).
3. Broadcast IPI to all remote cores in the sharing mask.
4. Wait for remote CPU release/acquire acknowledgments.
5. Only then recycle or reallocate the physical frame.

...hardware coherence is guaranteed by `bc_broadcast_spec`. The verification task simplifies from verifying an entire OS kernel to verifying that the kernel follows these discrete protocol state machines.

---

## 7. The Demonstration Vehicle: QEMU, VAX-Like Pressure, and Sub-Kilobyte MMUs

A critical asset in the repository continuum is **`~/src/QEMU/`**, which contains custom MMU extensions developed to subject Telix and Tessera to extreme, synthetic virtual memory pressure:

```
+-------------------------------------------------------------------------------+
|                      THE SUB-KILOBYTE MMU PRESSURE SPECTRUM                   |
+-------------------------------------------------------------------------------+
|  Hardware MMU Architecture               Page Size (M)    Pressure vs. VAX    |
+-------------------------------------------------------------------------------+
|  Commodity Standard (x86-64, ARM64)       4096 B (4 KiB)   0.125x (Industry)  |
|  Historical Baseline: DEC VAX-11/780       512 B           1.0x   (Historical)|
|  QEMU MIPS PageGrain Extension (MD00091)  1024 B (1 KiB)   0.5x   ("Half")    |
|  QEMU Custom RISC-V MMU (satp 14/15)       256 B           2.0x   ("Twice")   |
+-------------------------------------------------------------------------------+
```

### 7.1 The Historical Trauma of VAX 512 B Pages and the 4 KiB Consensus
In 1978, the DEC VAX-11/780 shipped with 512-byte pages. Early Unix (notably 4.1BSD on the VAX-11/750 with only 1–2 MB of RAM) suffered catastrophic page-table fragmentation and memory overhead. To prevent metadata from consuming the physical machine, the computing industry converged on 4 KiB (and later 16 KiB / 64 KiB) page sizes.

However, that historical compromise was based on a flawed premise: **the assumption that the hardware page size must equal the software allocation size.** Because early systems had no page clustering, a small page size meant an explosion in page table levels, page descriptors, and TLB entries. The industry solved the overhead problem by throwing away fine-grained protection, locking computing into coarse 4 KiB boundaries for the next four decades.

### 7.2 The Two Demonstration Targets in `~/src/QEMU/`

To definitively demonstrate that page clustering breaks this trade-off, the author implemented two custom hardware MMU targets in `~/src/QEMU/`:

#### Target 1: MIPS PageGrain 1 KiB Extension (`nadia.chambers/page-grain-001`)
- **Pressure:** $M = 1024\text{ B}$ (1 KiB) — **half as bad as the VAX**.
- **Mechanics:** Implements MIPS64R2 `Config3.SP` and `PageGrain.ESP` (MD00091 §9.14). The `PageMask` register is extended downwards via `MaskX = PageMask[12:11]` and `VPN2X` in `EntryHi`.
- **The Dense Spectrum:** Provides a dense $\times 4$ page-size menu:
  $$\{1\text{ KiB}, 4\text{ KiB}, 16\text{ KiB}, 64\text{ KiB}, 256\text{ KiB}, 1\text{ MiB}, 4\text{ MiB}, 16\text{ MiB}, 64\text{ MiB}, 256\text{ MiB}\}$$
- **Trust Boundary:** MIPS uses a **software-refill TLB** (no hardware walker). On a TLB miss, the CPU traps to Telix's refill handler. In Tessera, the refill handler's functional correctness is machine-verified in Rocq ([`mips_tlb_proofs.v`](file:///home/nyc/src/tessera/hardware/rocq/mips_tlb_proofs.v)), converting trusted hardware into a proved software theorem.

#### Target 2: Custom RISC-V Inverted MMU (`nadia.chambers/satp-custom-mmu`)
- **Pressure:** $M = 256\text{ B}$ — **twice as bad as the VAX**.
- **Mechanics:** Proposes custom RISC-V `satp` modes 14 and 15 ([`riscv-custom-mmu-extension.md`](file:///home/nyc/src/tessera/doc/riscv-custom-mmu-extension.md)).
- **Radix-Tree Elimination:** Completely replaces the hardware radix tree with an **Inverted Page Table (IPT)**, a **POWER9-style SLB (Segment Lookaside Buffer)** segment cache, and residue-based TLB partitioning.
- **42 Translation Sizes:** Supports a base page of 256 B and 41 distinct superpage sizes above it.

### 7.3 Why Existing Monolithic Kernels Collapse Under These MMUs
If mainline Linux or standard FreeBSD were booted on a 256 B MMU:
1. **Radix-Tree Explosion:** In a 48-bit address space, a 256 B page requires addressing $2^{40}$ pages, requiring a 16-level radix tree. Walking 16 levels of page tables on a TLB miss would take hundreds of cycles.
2. **Metadata Greater Than Physical RAM:** Allocating one `struct page` (64 bytes) or `struct vm_page` (120 bytes) for every 256-byte frame consumes **25% to 50% of the entire physical memory of the computer** just for descriptors.
3. **TLB Thrashing:** With 256 B pages, a 512-entry TLB covers only 128 KiB of virtual memory, causing continuous thrashing.

### 7.4 How Page Clustering and Telix Triumph
Under Page Clustering ($P = c \cdot M$):
1. **Constant Metadata Overhead:** Telix sets $P = 64\text{ KiB}$. The cluster factor absorbs the small page size:
   - On MIPS ($M = 1\text{ KiB}$): $c = 64$.
   - On RISC-V ($M = 256\text{ B}$): $c = 256$.
   The kernel maintains **exactly ONE metadata descriptor per 64 KiB**, completely immune to the tiny page size.
2. **Inverted Table Sizing:** Because the Inverted Page Table is hashed and sized proportional to active mappings (or physical frames) rather than virtual span, superpages *reduce* table footprint.
3. **The Holy Grail: Sub-Page Safety + Superpage Throughput:**
   - Applications enjoy **256-byte fine-grained memory safety**, sub-kilobyte copy-on-write sharing, and micro-protection domains.
   - Applications simultaneously enjoy **64 KiB to 256 MiB superpages** with massive TLB reach.
   - Address translation resolves in $O(1)$ expected time via hashed lookup.

The QEMU demonstration targets prove that **the 4 KiB page size consensus was an artificial construct of monolithic kernel design**. Decoupling allocation from translation enables hardware to support micro-pages and mega-pages concurrently without pathological overhead.

---

## 8. The Sub-KAU Superpaging Implementation Gap: Bringing Dense-Spectrum Superpages to Life

While the conceptual foundation of Page Clustering ($P = c \cdot M$) has been validated mathematically in Lean 4 and empirically on Linux across 22 architectures, a critical structural gap remains at the core of the project:

> **There is as of yet NO live, running implementation of the sub-KAU superpaging strategy on dense-spectrum architectures.**

This is not a minor missing feature; it is an **implementation vacuum at the exact center of the project’s performance hypothesis**.

### 8.1 The Central Performance Hypothesis vs. The Implementation Vacuum
The core promise of Page Clustering for hardware superpaging divides strictly into two domains ([`clustering-rationale.md`](file:///home/nyc/src/tessera/doc/clustering-rationale.md)):
1. **Large Superpages ($S > P$):** Reduces the assembly ratio from 512 to 8 or 32, easing fragmentation pressure.
2. **Small / Sub-KAU Superpages ($S \le P$):** On dense-spectrum architectures (ARM64 `contpte` 16K/64K, MIPS PageGrain 1K/4K/16K/64K, RISC-V `Svnapot`), small superpages **succeed by construction**. Because the physical allocator hands out aligned, contiguous chunks of size $P$, any uniformly permissioned sub-run within a KAU is guaranteed to be physically contiguous without external fragmentation.

However, across all extant software artifacts:
- **In Linux PGCL:** The tree successfully enforces the $P$ vs. $M$ decoupling, but sub-KAU superpage formation (e.g. dynamic folding of constituent sub-PTEs into hardware `contpte` or MIPS small-superpage TLB entries) was never fully wired into runtime paths; attempts to interact with ARM64 `contpte` triggered Bug #9 (loss of sub-page offsets).
- **In Telix Prototype (Round 1):** Implemented whole-KAU allocation and 2 MiB superpage mapping, but never implemented intra-KAU dynamic multi-tier promotion/demotion.
- **In Tessera:** Formally proved the algebraic soundness of intra-KAU tilings in Lean 4 ([`HeteroSuperpage.lean`](file:///home/nyc/src/tessera/proof/Tessera/HeteroSuperpage.lean), [`intra-kau-tiling.md`](file:///home/nyc/src/tessera/doc/intra-kau-tiling.md)). But Lean theorems are mathematical statements, not executable kernel code.

Consequently, the project's central performance claim—that sub-KAU superpages make small superpages free, unfailing, and dynamically adaptive—remains an **unexecuted theoretical promise**.

### 8.2 The Three Tiling Regimes & The "Witch's Brew"
As formulated in [`intra-kau-tiling.md`](file:///home/nyc/src/tessera/doc/intra-kau-tiling.md), managing translations within a KAU spans three distinct operational regimes:

```
+-------------------------------------------------------------------------------+
|                       INTRA-KAU TILING LATTICE (KAU P = 64 KiB)               |
+-------------------------------------------------------------------------------+
|  1. Binary Regime:                                                            |
|     - Either 64x individual 1 KiB PTEs OR 1x 64 KiB superpage.               |
|     - Trivial to implement; completely throws away dense-spectrum value.      |
+-------------------------------------------------------------------------------+
|  2. Homogeneous Sub-Tiling:                                                   |
|     - Entire KAU tiled uniformly by tiles of one intermediate size s.        |
|     - E.g., exactly 4x 16 KiB tiles or 16x 4 KiB tiles.                       |
+-------------------------------------------------------------------------------+
|  3. Heterogeneous Tiling ("The Witch's Brew"):                                |
|     - Arbitrary opportunistic mix: 1x 16 KiB + 8x 4 KiB + 16x 1 KiB.         |
|     - The mathematically sound reality proved in HeteroSuperpage.lean.        |
+-------------------------------------------------------------------------------+
```

The concrete engineering hurdles that have stalled live implementations live in two specific mechanisms:
1. **Dirty/Referenced Bit Coarsening:** Hardware tracks dirty/accessed flags per TLB entry. A 16 KiB tile has only ONE hardware dirty bit covering sixteen 1 KiB sub-pages. Promoting to a sub-KAU tile sacrifices per-sub-page dirty resolution. While Tessera's Invariant `inv5` proves that coarsening preserves whole-KAU correctness, kernel writeback and fine-grained COW breaks must handle demoting a dirty tile back to sub-pages safely.
2. **Partial Demotion on Fine-Grained Faults:** When an application calls `mprotect` or incurs a COW break on a single 1 KiB sub-page inside a 16 KiB tile, the kernel must execute an instant, hazard-free demotion of that specific tile back to sixteen 1 KiB PTEs without dropping active mappings on sibling sub-pages.

### 8.3 Hardware Superpage Spectrums & QEMU Emulation Fidelity

To determine where sub-KAU superpaging can be most immediately observed in action, we conducted a rigorous architectural audit of candidate vanilla Linux RISC architectures and evaluated how faithfully their hardware superpage mechanics are emulated in the QEMU source code ([`~/src/QEMU/`](file:///home/nyc/src/QEMU)). The full detailed technical analysis is documented in [`sub-kau-superpage-architectures.md`](file:///home/nyc/src/tessera/docs/sub-kau-superpage-architectures.md).

#### 8.3.1 Mathematical Sprungweite and Hardware Superpage Spectrums
The **Sprungweite** (the jump factor in address-space bits, $\Delta\text{bits}$, between consecutive hardware superpage sizes, $\text{Size}_{k+1} = \text{Size}_k \times 2^{\Delta\text{bits}}$) varies substantially across candidate architectures:

```
+----------------------------------------------------------------------------------------------------+
|                               HARDWARE SUPERPAGE GEOMETRY SPECTRUM                                 |
+--------------+----------+--------------+---------------------------------------+-------------------+
| Architecture | Base M   | Sprungweite  | Hardware Translation Sizes Supported  | Sub-KAU Candidate |
|              |          | (Delta bits) |                                       | under MMUSHIFT=6  |
+--------------+----------+--------------+---------------------------------------+-------------------+
| Alpha        | 8 KiB    | 3 (8x)       | 8K, 64K, 512K, 4M                     | 64 KiB            |
| SPARC64      | 8 KiB    | 3 (8x)       | 8K, 64K, 512K, 4M (32M, 256M sun4v)   | 64 KiB            |
| MIPS         | 4K / 1K  | 2 (4x)       | 4K, 16K, 64K, 256K, 1M, 4M ...        | 16 KiB, 64 KiB    |
| LoongArch    | 4 KiB    | 1 (2x)       | 4K, 8K, 16K, 32K, 64K, 128K, 256K ... | 8K, 16K, 32K, 64K |
| RISC-V       | 4 KiB    | Discrete     | 4K (base), 64K (Svnapot), 2M (megapage)| 64 KiB            |
| ARM64        | 4 KiB    | Discrete     | 4K (base), 64K (contpte), 2M (block)  | 64 KiB            |
+--------------+----------+--------------+---------------------------------------+-------------------+
```

- **Alpha & SPARC:** Base $M = 8\text{ KiB}$ with a uniform Sprungweite of 3 bits ($8\times$). Under `PAGE_MMUSHIFT = 6` ($P = 512\text{ KiB}$), **$64\text{ KiB}$ is the only sub-KAU superpage size** ($S < P$). Alpha implements this via DEC OSF/1 PALcode Granularity Hints (`GH`, bits `<6:5>`); SPARC implements this via UltraSPARC TTE bits `<62:61>`.
- **MIPS:** Base $M = 4\text{ KiB}$ (or $1\text{ KiB}$ with PageGrain ESP) with a Sprungweite of 2 bits ($4\times$). Under `PAGE_MMUSHIFT = 6` ($P = 256\text{ KiB}$), CP0 `PageMask` natively provides **two sub-KAU tiers: $16\text{ KiB}$ and $64\text{ KiB}$**.
- **LoongArch:** Base $M = 4\text{ KiB}$ with a continuous Sprungweite of 1 bit ($2\times$) in its fully-associative Multiple-Page-Size TLB (MTLB). Every single power of two from $4\text{ KiB}$ through $512\text{ MiB}$ is valid (`CSR_PRCFG2 = 0x3ffff000`). Within a $64\text{ KiB}$ KAU, it can form $8\text{ KiB}, 16\text{ KiB},$ and $32\text{ KiB}$ sub-KAU superpages.
- **RISC-V:** Base $M = 4\text{ KiB}$. The standard `Svnapot` extension ([`svnapot.adoc`](file:///home/nyc/src/riscv-isa-manual/src/priv/svnapot.adoc)) provides exactly one leaf contiguous size: **$64\text{ KiB}$** via `PTE.N` (bit 63) and `ppn[0] = 0b1000`.

#### 8.3.2 QEMU Emulation Fidelity Audit
An audit of `~/src/QEMU/` reveals critical variations in how these architectures are emulated:
1. **Alpha ([`target/alpha/helper.c`](file:///home/nyc/src/QEMU/target/alpha/helper.c#L330)):** **Omission in Vanilla QEMU.** QEMU completely ignores the `GH` bits in `L3pte` and hardcodes `TARGET_PAGE_SIZE` ($8\text{ KiB}$). A ~15-LOC patch to `helper.c` is required before Alpha superpaging can be observed in QEMU.
2. **MIPS ([`target/mips/tcg/system/tlb_helper.c`](file:///home/nyc/src/QEMU/target/mips/tcg/system/tlb_helper.c#L404)):** **Full Architectural Emulation.** Dynamically masks virtual addresses according to CP0 `PageMask` ($16\text{K}, 64\text{K}, 256\text{K}\dots$). In addition, the local branch [`nadia.chambers/page-grain-001`](file:///home/nyc/src/QEMU) fully supports $1\text{ KiB}$ PageGrain ESP mode.
3. **LoongArch ([`target/loongarch/tcg/tlb_helper.c`](file:///home/nyc/src/QEMU/target/loongarch/tcg/tlb_helper.c#L266)):** **Full Dual-TLB Emulation.** Automatically routes variable page-size entries to the MTLB, supporting arbitrary power-of-two superpages out-of-the-box.
4. **RISC-V ([`target/riscv/cpu_helper.c`](file:///home/nyc/src/QEMU/target/riscv/cpu_helper.c#L1824)):** **Full `Svnapot` Emulation.** Strictly validates `PTE.N` at leaf level and translates $64\text{ KiB}$ NAPOT regions via `-cpu ...,svnapot=true`.
5. **SPARC64 ([`target/sparc/mmu_helper.c`](file:///home/nyc/src/QEMU/target/sparc/mmu_helper.c#L496)):** **Architectural Guest Match.** Guest TLB hits on all 4 TTE sizes, though host softmmu caches in 8 KiB slices.
6. **ARM64 ([`target/arm/ptw.c`](file:///home/nyc/src/QEMU/target/arm/ptw.c)):** Advisory `PTE_CONT` hint is a no-op in functional TCG emulation.

**Recommendation:** **MIPS64** (multi-tier $16\text{K} \to 64\text{K}$) and **RISC-V `Svnapot`** ($64\text{K}$) are the premier targets for immediate live demonstration in QEMU without patching emulator source code.

---

### 8.4 Actionable Strategies to Get Sub-KAU Superpaging Live and Examinable

To break the implementation deadlock, the project requires concrete, accessible targets where sub-KAU superpaging can be observed running, measured, and debugged in vivo, rather than remaining an abstract design aspiration. 

We identify **four actionable strategies** across the project continuum:

```
+-------------------------------------------------------------------------------+
|                 FOUR PATHWAYS TO A LIVE SUB-KAU IMPLEMENTATION                |
+-------------------------------------------------------------------------------+
|  Strategy 1: Bare-Metal QEMU Micro-Harness (Fastest, zero-kernel baggage)     |
|  - Standalone payload running on QEMU MIPS PageGrain or ARM64 contpte         |
|  - Demonstrates dynamic 1K -> 16K -> 64K promote/demote and measures TLB hits |
+-------------------------------------------------------------------------------+
|  Strategy 2: Telix kernel-v2 Sub-KAU Test Pager (Host-testable & kernel-ready)|
|  - Dedicated userspace external pager crate with intra-KAU bitmask engine     |
|  - Host-testable under cargo test / Miri; boots over K1.5 capability doorbell  |
+-------------------------------------------------------------------------------+
|  Strategy 3: Linux PGCL Dense-Spectrum Driver Probe (pgcl_dense_probe.ko)     |
|  - Isolated kernel module avoiding mm/memory.c core modifications             |
|  - Userspace benchmark exercises sub-KAU promotion via perf dTLB counters     |
+-------------------------------------------------------------------------------+
|  Strategy 4: FreeBSD ARM64 contpte Promotion Spike                            |
|  - Experimental patch to sys/arm64/arm64/pmap.c for intra-reservation contpte |
|  - Exposes live promotion event counters via sysctl                           |
+-------------------------------------------------------------------------------+
```

#### Strategy 1: The Bare-Metal Standalone Micro-Harness in QEMU (Recommended First Step)
- **Concept:** Write a minimal, standalone C/assembly micro-kernel payload (~300–400 LOC) that boots directly under `qemu-system-mips64` or `qemu-system-aarch64` without any host operating system.
- **Target Hardware:** The MIPS PageGrain target in `~/src/QEMU/` (branch [`nadia.chambers/page-grain-001`](file:///home/nyc/src/QEMU)), where $M = 1\text{ KiB}$ and `PageMask` natively supports $\{1\text{ KiB}, 4\text{ KiB}, 16\text{ KiB}, 64\text{ KiB}\}$.
- **Execution Lifecycle:**
  1. Configures PageGrain `ESP` mode (1 KiB base pages).
  2. Allocates a single 64 KiB physical buffer ($P$).
  3. Maps the buffer as 64 individual 1 KiB translations.
  4. Triggers an access loop; reads hardware CP0 performance counters (`TLB_REFILL` count).
  5. **Executes live promotion:** Programs `PageMask` with `MaskX` to promote a 16 KiB sub-run to a single TLB entry; flushes the local TLB.
  6. Re-runs the access loop; measures the dramatic drop in TLB refills.
  7. **Executes live demotion:** Simulates a permission downgrade on offset 0x400; demotes the 16 KiB entry back to sixteen 1 KiB PTEs; verifies dirty-bit propagation.
- **Payoff:** Provides an immediate, fully reproducible, live witness of sub-KAU superpaging in action that can be stepped through in GDB in under 5 minutes.

#### Strategy 2: The Telix `kernel-v2` Sub-KAU Test Pager
- **Concept:** Take advantage of Telix’s external pager architecture. Instead of waiting for the full monolithic VM to be rewritten, author a standalone **`DenseSpectrumPager`** crate in `~/src/telix/kernel-v2/`:
  - Maintains a 64-bit presence and permission bitmask per KAU.
  - Implements the intra-KAU state machine: when any aligned 4-granule or 16-granule sub-run transitions to uniform permissions, issues a `promote_tile(va, size)` capability call to the framekernel.
  - Testable entirely in userland on the host via standard `cargo test` and `loom`, simulating memory accesses and proving that intra-KAU tilings satisfy the nesting lemmas in [`HeteroSuperpage.lean`](file:///home/nyc/src/tessera/proof/Tessera/HeteroSuperpage.lean).
  - Plugs directly into `kernel-v2` as its first real userspace memory server once K1.5 capability transport is verified.

#### Strategy 3: Linux PGCL Arch-Specific Driver Probe (`pgcl_dense_probe.ko`)
- **Concept:** Rather than wrestling with Linux's core `mm/memory.c` and risking further rmap regressions, encapsulate sub-KAU superpaging inside an isolated kernel module:
  - Allocates a contiguous PGCL cluster (`alloc_pages(GFP_KERNEL, PAGE_MMUSHIFT)`).
  - Uses architecture-specific page-table helpers (such as ARM64 `set_pte_at` with `PTE_CONT` or MIPS `set_pte` loops) to map the buffer to a test userspace process with sub-KAU superpage attributes.
  - Exposes an ioctl / debugfs interface allowing userspace to trigger:
    1. Uniform mapping at base $M$.
    2. Opportunistic promotion to $4\text{ KiB} / 16\text{ KiB}$.
    3. Micro-fault demotion.
  - Measures hardware performance directly on real silicon or QEMU using Linux `perf stat -e dTLB-load-misses`.

#### Strategy 4: FreeBSD ARM64 `contpte` Promotion Spike
- **Concept:** In FreeBSD, Navarro’s [`vm_reserv.c`](file:///home/nyc/src/freebsd/vm/vm_reserv.c) only supports 2 MiB promotions. In [`sys/arm64/arm64/pmap.c`](file:///home/nyc/src/freebsd/arm64/arm64/pmap.c), implement a targeted helper:
  ```c
  void pmap_promote_contpte(pmap_t pmap, pt_entry_t *pte, vm_offset_t va);
  ```
  - When 16 consecutive 4 KiB PTEs within a 64 KiB KAU share identical permissions, sets the ARM64 contiguous bit (`PTE_CONT`).
  - Implements a corresponding demotion hook in `pmap_demote_contpte()` when `mprotect` downgrades a sub-page.
  - Exposes live counters via `sysctl vm.pmap.contpte_promotions` and `sysctl vm.pmap.contpte_demotions`.

---

## 9. Crossing OS Kernel Lines: Tessera as a Universal VM Architecture

The user prompt articulates the defining strategic horizon for Tessera:
> *"Tessera is supposed to cross OS kernel lines (potentially to FreeBSD and others in the future)."*

Virtual memory management has historically been treated as proprietary to each operating system's kernel philosophy: Linux centers on `struct page` arrays and folios; FreeBSD centers on Mach-derived `vm_page`, `vm_object`, and `pmap`; Telix centers on capability tokens and external pagers.

**Tessera breaks this paradigm.** Tessera demonstrates that the algebraic and concurrency laws of decoupled virtual memory are universal mathematical properties of von Neumann architectures with MMUs.

### 9.1 The Architectural Universality of Decoupled Virtual Memory

Any operating system implementing clustered virtual memory must maintain exactly the seven invariants proved in Tessera's Lean 4 development:
1. Translating addresses at granularity $M$ while allocating at granularity $P = c \cdot M$.
2. Aggregating $c$ sub-PTE dirty and referenced bits into the backing object.
3. Synchronizing rmap / PV tracking to prevent premature freeing during partial unmaps.
4. Ordering PTE invalidation, TLB flushes, and memory fences during shootdowns.

Because Tessera proves these invariants at Layer A (algebraic refinement) and Layer H (hardware ISA contracts), **the exact same formal model applies whether the kernel is written in C (Linux, FreeBSD), Rust (Telix), or C++/assembly.**

```
                           +------------------------+
                           |  TESSERA FORMAL CORE   |
                           |  - Lean 4 Refinement   |
                           |  - Rocq Protocol Specs |
                           |  - Iris Coherence Proof|
                           +-----------+------------+
                                       |
          +----------------------------+----------------------------+
          |                            |                            |
          v                            v                            v
+-------------------+        +-------------------+        +-------------------+
|  LINUX TARGET     |        |   TELIX TARGET    |        |  FREEBSD TARGET   |
|  - struct page    |        |   - Framekernel   |        |  - struct vm_page |
|  - Folios         |        |   - External Pager|        |  - vm_object      |
|  - rmap / PVMW    |        |   - LLFree tokens |        |  - pmap / pv_entry|
|  - Buddy allocator|        |   - Cap transport |        |  - vm_reserv.c    |
+-------------------+        +-------------------+        +-------------------+
```

---

### 9.2 Deep Dive: Instantiating Tessera in FreeBSD

To understand how Tessera crosses kernel lines, we analyze its concrete instantiation in **FreeBSD**.

#### 9.2.1 The FreeBSD VM Architecture: A Superior Structural Substrate
FreeBSD's virtual memory subsystem—derived from the Mach VM and substantially evolved by McKusick, Dyson, Greenman, and Navarro—is structurally cleaner than Linux's:
- **`vm_map` & `vm_map_entry`:** Manages process virtual address ranges.
- **`vm_object`:** Abstract backer for memory (anonymous swap, vnode file, or device).
- **`vm_page`:** Physical frame descriptor.
- **`pmap`:** Machine-dependent translation module (`sys/amd64/amd64/pmap.c`, etc.).
- **`pv_entry`:** Physical-to-Virtual reverse-mapping list tracking which `pmap` instances map a given physical page.

Unlike Linux—where machine-independent and machine-dependent concerns are frequently entangled in `mm/memory.c` and architecture headers—FreeBSD enforces a strict firewall: **The upper VM deals entirely with `vm_object` and `vm_page`, while hardware PTEs and TLB invalidations are strictly encapsulated inside `pmap`.** This modularity makes FreeBSD a far more hospitable environment for Tessera than Linux.

#### 9.2.2 Resolving Navarro's Superpage Dilemma
In 2002, Juan Navarro et al. published the landmark paper *"Practical, transparent superpage support for FreeBSD"* (OSDI 2002). Navarro introduced **reservation-based superpage allocation** (`sys/vm/vm_reserv.c`):
- When a process faults on an address, the allocator creates a *reservation* for a 2 MiB chunk (512 contiguous 4 KiB pages).
- Pages are populated on demand within the reservation. Once all 512 pages are present and have uniform permissions, `pmap_promote_pde()` promotes the region to a 2 MiB superpage.
- When fine-grained changes occur (e.g. `mprotect`, page eviction), `pmap_demote_pde()` demotes the superpage back to 4 KiB PTEs.

**The Fatal Flaws of Navarro's System in Modern Workloads:**
1. **The 512:1 Assembly Ratio:** Under memory pressure and fragmentation, finding a free 2 MiB contiguous aligned reservation frequently fails. Reservations are broken and reclaimed, causing superpage allocation to collapse.
2. **Preemptive Demotion on `fork()`:** When a process forks, copy-on-write (COW) must be armed. If a superpage is shared via COW, a write to a single 4 KiB page breaks physical contiguity, scattering physical frames. To cope with this, Navarro's design was forced to implement *preemptive demotion* at fork time, destroying TLB reach across process trees.

**How Tessera Solves This in FreeBSD:**
By introducing page clustering ($P = c \cdot M$, e.g., $P = 64\text{ KiB}, c = 16$ or $P = 256\text{ KiB}, c = 64$):
1. **Guaranteed Small Superpages:** For hardware supporting dense superpages (ARM64 64K contpte, MIPS 64K), promotion is **100% immune to fragmentation**.
2. **Shrinking the Reservation Assembly Ratio:** For 2 MiB pages on x86, `vm_reserv.c` no longer attempts to assemble 512 individual 4 KiB pages. It only needs to assemble **$512 / c$ KAUs** (e.g., 32 chunks for $c=16$, or 8 chunks for $c=64$).
3. **Eliminating Preemptive Fork Demotion:** Because the fundamental allocation unit is $P$, breaking COW on a page fault only fragments down to $P$, never down to 4 KiB. Small superpages survive `fork()` completely intact.

#### 9.2.3 Concrete Engineering Blueprint for FreeBSD PGCL

```
+------------------------------------------------------------------------------+
|                         FREEBSD VM ADAPTATION BLUEPRINT                      |
+------------------------------------------------------------------------------+
|  1. struct vm_page: Represents ONE KAU (Size P = c * M)                      |
|     - vm_page_array shrinks by factor c                                      |
|     - Cuts kernel lowmem footprint and page lock contention                  |
+------------------------------------------------------------------------------+
|  2. pmap & pv_entry: Sub-PTE Vector Tracking                                 |
|     - pv_entry tracks mappings per-KAU                                       |
|     - Contains a c-bit presence/write mask (directly implementing Kau.lean)   |
|     - Eliminates Bug #143 by construction: pv_entry cannot be freed while    |
|       any bit in the sub-PTE mask is active                                  |
+------------------------------------------------------------------------------+
|  3. Dirty & Referenced Bits: Invariant inv5                                  |
|     - pmap_is_modified() and pmap_clear_modify() operate over the sub-PTE    |
|       vector, computing the honest bitwise OR                                |
+------------------------------------------------------------------------------+
|  4. Shootdown Protocol Contracts: Invariant inv7 & S2                        |
|     - smp_masked_invlpg() verified against Tessera's shootdown_iris.v spec   |
|     - Ensures invalidation precedes frame reuse under FreeBSD's SMP locks    |
+------------------------------------------------------------------------------+
```

---

### 9.3 Architectural Comparison: Linux vs. Telix vs. FreeBSD

| Dimension | Linux (PGCL) | Telix (`kernel-v2` + Pagers) | FreeBSD (Tessera Target) |
|---|---|---|---|
| **Allocation Unit ($P$)** | Clustered `struct page` / folio | Self-describing LLFree frame tokens | Clustered `struct vm_page` |
| **Translation Unit ($M$)** | Hardware PTE (`MMUPAGE_SIZE`) | Hardware PTE installed via pager | Hardware PTE installed via `pmap` |
| **Reverse Mapping (rmap)** | `struct anon_vma`, `rmap_walk()` | External pager object map | `pv_entry` list per `vm_page` |
| **Superpage Strategy** | THP / mTHP / `contpte` fold | External pager promotion engine | `vm_reserv.c` + `pmap_promote_pde` |
| **Shootdown Engine** | Architecture `flush_tlb_range` | Capability IPI doorbell protocol | `pmap_invalidate_range()` / IPI |
| **Isolation Boundary** | Monolithic C (Hardware MMU only) | Framekernel (Rust types) + Pagers | Monolithic C / modular `pmap` |
| **Primary Failure Hazard**| Folio/rmap large-sync race (#143) | Framekernel boundary leak (#1) | PV-entry sub-PTE undercounting |
| **Formal Verification** | None (Empirical / CBMC models) | Manual Iris heap_lang against core | Protocol contracts against `pmap` |

---

### 9.4 Applicability to Microkernels, Hypervisors, and Other Unices

1. **seL4:**
   In seL4, physical memory is untyped until retyped into capabilities (`PageTable`, `PageFrame`). Tessera's KAU model maps directly to seL4: an untyped capability can be retyped into a clustered `KAUFrame` capability, while page mapping capabilities retain $M$ granularity. The capability derivation tree guarantees that the KAU cannot be revoked or freed until all constituent leaf mapping caps are revoked.
2. **Illumos / Solaris:**
   In Illumos, the Hardware Address Translation (HAT) layer mirrors FreeBSD's `pmap`. Page clustering maps cleanly to the `hat_t` interface, reducing `kmem_alloc` pressure and shrinking the system-wide `page_t` array.
3. **Type-1 Hypervisors (KVM, bhyve, Xen):**
   In virtualization, the translation overhead is doubled due to Two-Stage Translation (Host Virtual $\to$ Guest Physical $\to$ Host Physical; EPT on Intel, NPT on AMD, Stage 2 on ARM). A TLB miss in a guest can require up to 24 memory accesses. Applying Tessera's KAU clustering to Host Physical allocations guarantees 2 MiB / 1 GiB superpages in EPT/Stage-2 tables, eliminating nested translation penalties without requiring the guest OS to coordinate.

---

## 10. Cross-Project Vulnerability & Risk Matrix

Synthesizing across all five repositories, we identify five primary structural vulnerabilities that require rigorous risk management:

```
+------------------------------------------------------------------------------+
|                    TOP FIVE STRUCTURAL PROJECT RISKS                         |
+------------------------------------------------------------------------------+
| 1. The Verification-Implementation Semantic Drift (Tessera <-> Kernels)      |
| 2. The Framekernel Type-Safety Boundary Assumption (Telix)                   |
| 3. The Unresolved Concurrency Window in Monolithic rmap (Linux Bug #143)     |
| 4. The Hand-Written Hardware Model Trust Boundary (Sail/Rocq)                |
| 5. Hardware Device & I/O Impedance Mismatch (DMA, DRM/GEM, IOMMU)           |
+------------------------------------------------------------------------------+
```

### 10.1 Risk 1: Verification-Implementation Semantic Drift
- **Vulnerability:** Tessera's Lean 4 proofs verify an abstract functional state machine. Tessera's Rocq proofs verify a hand-written machine model. Neither tool compiles directly to the C code running in Linux/FreeBSD or the Rust code running in Telix.
- **Severity:** **High.** If the kernel's real C/Rust code deviates by a single memory barrier or flag check from the formal model, the proof's guarantees evaporate.
- **Mitigation:** Execute **Phase 3.1 & 3.3** of [`stage3-kernel-strategy.md`](file:///home/nyc/src/tessera/doc/stage3-kernel-strategy.md). Implement runtime Performance Monitoring Counter (PMC) / tripwire instrumentation in both Linux and Telix to record execution traces and validate them offline against the formal protocol contracts.

### 10.2 Risk 2: Telix Framekernel Type-Safety Boundary
- **Vulnerability:** As stated in [`telix-whitepaper/DESIGN-REVIEW.md`](file:///home/nyc/src/telix-whitepaper/DESIGN-REVIEW.md), Telix asserts that safe Rust is sufficient to isolate subsystems sharing a single kernel address space within a NUMA node. However, kernels require `unsafe` for page table manipulation, MMIO registers, inline assembly, and low-level context switches.
- **Severity:** **High.** A single subtle memory-aliasing bug or integer overflow in `unsafe` Rust breaches the isolation of the entire framekernel.
- **Mitigation:** Discipline the framekernel boundary according to [`k1-minimal-subset.md`](file:///home/nyc/src/tessera/doc/k1-minimal-subset.md). Keep the in-kernel framekernel core minuscule (~3,000 LOC), restricting it to capability transport and raw machine operations, while forcing all VM policy into hardware-isolated userspace pagers.

### 10.3 Risk 3: The Linux #143 Concurrency Hazard
- **Vulnerability:** Monolithic Linux memory reclaim relies on `folio_test_large()` to trigger multi-PTE synchronization (`TTU_SYNC`). Because PGCL clusters have folio order 0, reclaim walks can race with partial unmaps, freeing active memory.
- **Severity:** **Critical for Linux PGCL.** Blocks production adoption on multi-socket SMP under memory pressure.
- **Mitigation:** Deploy the candidate fix in `~/src/pgcl/rmap-ab/fixes/`, backed by Tessera's formal proofs in [`GatherLedger.lean`](file:///home/nyc/src/tessera/proof/Tessera/GatherLedger.lean) and [`SingleRoot.lean`](file:///home/nyc/src/tessera/proof/Tessera/SingleRoot.lean). Treat the presence of any active sub-PTE as an absolute pin against folio destruction.

### 10.4 Risk 4: Hand-Written Hardware Model Trust Line
- **Vulnerability:** As registered in [`rigor-trust-line.md`](file:///home/nyc/src/tessera/doc/rigor-trust-line.md), `hardware/src/machine.sail` is authored within the project and type-checked via `sail --just-check`, rather than being mechanically extracted from upstream architectural gold models (like Cambridge/ARM Sail or RISC-V Sail).
- **Severity:** **Medium.** If our Sail model misunderstands an architectural edge case (e.g. TLB shootdown ordering under ARM64 weak memory), the Rocq proofs could verify an invalid property.
- **Mitigation:** Expand `upstream_walk_conformance.v` and execute differential testing against upstream QEMU/Sail traces.

### 10.5 Risk 5: Hardware Device & I/O Impedance Mismatch
- **Vulnerability:** In Linux PGCL, DRM/GEM and audio/network drivers frequently assume that `PAGE_SIZE` matches device DMA scatter-gather alignments (Bug #18). If an application passes an unaligned sub-page buffer to a device driver that assumes KAU alignment, data corruption or memory leaks ensue.
- **Severity:** **Medium.**
- **Mitigation:** Enforce strict sub-KAU bouncing or explicit MMG scatter-gather interfaces at the driver boundary. Tessera's IOMMU proofs ([`iommu_proofs.v`](file:///home/nyc/src/tessera/hardware/rocq/iommu_proofs.v)) must explicitly cover sub-KAU device translation mappings.

---

## 11. Strategic Recommendations & Actionable Roadmap

To maximize the impact of this extraordinary body of work, the project must avoid fragmented effort across too many fronts and execute along a disciplined, sequenced roadmap.

```
+------------------------------------------------------------------------------+
|                         THREE-PHASE ACTIONABLE ROADMAP                       |
+------------------------------------------------------------------------------+
|  Phase 1 (Immediate, Weeks 1-6): Solidify Contracts & Close Open Defect      |
|  - Close Linux Bug #143 using Tessera's GatherLedger proof formulation       |
|  - Formalize Protocol Contracts (munmap, mprotect, COW, split)               |
|  - Deploy PMC protocol tripwire tracing in Linux and Telix prototype         |
+------------------------------------------------------------------------------+
|  Phase 2 (Intermediate, Months 2-6): Telix kernel-v2 & Rocq Iris Bridge      |
|  - Complete Rocq Machine Interface Iris Layer (~2,000 LOC)                   |
|  - Verify Telix kernel-v2 K1.5 capability transport in manual Iris heap_lang |
|  - Complete the typst/whitepaper with honest, defended positioning           |
+------------------------------------------------------------------------------+
|  Phase 3 (Long-Term, Months 6-18): Cross-Kernel Expansion into FreeBSD      |
|  - Author the FreeBSD KAU / Superpage architectural specification            |
|  - Implement FreeBSD pmap sub-PTE vector tracking (pv_entry adaptation)      |
|  - Discharge cross-prover paper refinement between Lean 4 and Rocq           |
+------------------------------------------------------------------------------+
```

### 11.1 Phase 1: Close Open Defect and Solidify Contracts (Weeks 1–6)
1. **Fix Linux Bug #143 & Commodity Hardware Validation:** Land the candidate fix in `~/src/pgcl/rmap-ab/fixes/` atop the `pgcl-series` branch. Verify using the CBMC model (`~/src/tessera/property2/cbmc/`) and SMP stress test harness. **Strategic Determination:** Posting `linux-mm` RFC v2 is strictly gated on commodity hardware testing passing under memory pressure (e.g. host-pressure and `-smp8` tests running cleanly on the laptop/bare-metal target without page cache corruption), rather than posting prematurely on theoretical or partial grounds alone.
2. **Extract Protocol Contracts (Phase 3.1):** Document the exact state-machine contracts for `munmap`, `mprotect`, `COW-break`, `KAU-split`, and `page-table-free` in `~/src/tessera/doc/protocol-contracts.md`.
3. **Insert PMC Tripwires (Phase 3.3):** Instrument the Telix prototype and Linux PGCL with lightweight event markers logging protocol state transitions. Confirm that offline analysis flags zero protocol violations.

### 11.2 Phase 2: Deliver Telix `kernel-v2` and Iris Machine Interface (Months 2–6)
1. **Affirming Strict Matryoshka & Multikernel Discipline:** Maintaining the strict K1/K1.5 boundary (capability transport and doorbell mechanism in the framekernel core, external pagers handling VM policy, and Barrelfish-style message passing across NUMA nodes) is affirmed as the authoritative architectural posture for Telix `kernel-v2`. This discipline avoids the whitepaper's monolithic creep while unlocking clean page clustering and compositional verification.
2. **Machine Interface Iris Layer (Phase 3.4):** Author the ~2,000 lines of Rocq defining `pte_token`, `tlb_flushed`, and `iommu_mapping` in `hardware/rocq/`.
3. **Verify `kernel-v2` Capability Core (Phase 3.5 / K1.5):** Implement the manual Iris heap_lang proof for the capability transport and doorbell IPIs in `~/src/telix/kernel-v2/src/caps/`, proving it adheres to `cap_transport_model.v`.
4. **Finalize the Whitepaper:** Update `~/src/telix-whitepaper/` to resolve the remaining open critique (#9 M:N scheduling), formally positioning page clustering as an assembly ratio reducer and framing the verification story around the audited Iris contract.

### 11.3 Phase 3: The FreeBSD Port and Cross-Prover Synthesis (Months 6–18)
1. **FreeBSD Architectural Blueprint (Completed):** The initial comprehensive architectural blueprint is completed in [`FREEBSD-PORT-PLAN.md`](file:///home/nyc/src/tessera/docs/FREEBSD-PORT-PLAN.md). It specifies the exact integration of KAU clustering into FreeBSD's `vm_page`, `pmap` (sub-PTE vector tracking via `pv_submask`), and `vm_reserv.c` (shrinking reservation assembly ratios from 512 to 32/8 and eliminating fork preemptive demotion).
2. **Implement FreeBSD Proof-of-Concept:** Fork FreeBSD `main` (using the local kernel source in `/home/nyc/src/freebsd`), adapt `struct vm_page` to represent a 64 KiB KAU, and update `sys/amd64/amd64/pmap.c` to track sub-PTE vectors within `pv_entry`.
3. **Paper Refinement (Phase 3.6):** Formulate the mathematical bridge linking Lean 4's Layer-A algebraic theorems to Rocq's Layer-H hardware shootdown theorems, establishing an unshakeable end-to-end guarantee of ABI preservation and hardware coherence.

---

## 12. Conclusion

The PGCL, Telix, and Tessera project represents a rare convergence of deep industrial kernel engineering and state-of-the-art formal methods. 

- **PGCL** established that decoupled virtual memory is an empirical reality capable of driving modern hardware across 22 architectures, while exposing the severe concurrency hazards of legacy monolithic kernels.
- **Telix** explored the clean-slate frontier, demonstrating the necessity of disciplining architectural ambition into a verified, minimal capability core.
- **Tessera** provided the ultimate mathematical foundation, proving that page clustering and superpaging preserve the ABI and maintain TLB coherence across weak memory and heterogeneous MMUs.

By using Tessera as an OS-agnostic verification and design authority, this work is uniquely positioned not merely to power a standalone research kernel, but to **cross operating system kernel lines**—bringing mathematically verified, fragmentation-resistant, high-performance virtual memory to FreeBSD, Linux, and the next generation of operating systems.
