# Architectural Spectrum & QEMU Emulation Analysis for Sub-KAU Superpaging

**Comparative Architectural Mechanics, Dense Superpage Spectrums, and QEMU Emulation Fidelity**

**Location:** `~/src/tessera/docs/sub-kau-superpage-architectures.md` (canonical: `~/src/tessera/doc/sub-kau-superpage-architectures.md`)  
**Scope:** `~/src/QEMU/`, `~/src/linux/`, `~/src/riscv-isa-manual/`, `~/src/tessera/`, and `~/Dokumente/LoongArch3A5000.pdf`  
**Status:** Authoritative Architectural Reference  

---

## 1. Executive Overview

A foundational premise of Page Clustering ($P = c \cdot M$) is that it solves the superpaging fragmentation dilemma in two complementary ways:
1. **Large Superpages ($S > P$):** Reduces the assembly ratio by a factor of $c$ (e.g. from 512:1 to 32:1 or 8:1), making multi-megabyte reservations vastly easier to assemble and immune to COW scatter at `fork()`.
2. **Sub-KAU Superpages ($S \le P$):** On dense-spectrum architectures, intermediate superpages **succeed by construction without external fragmentation**. Because physical memory is allocated in aligned, contiguous chunks of size $P$, any aligned sub-run within a KAU that transitions to uniform permissions is guaranteed to be physically contiguous.

While Tessera has formally proved the algebraic correctness of intra-KAU heterogeneous tilings in Lean 4 ([`HeteroSuperpage.lean`](file:///home/nyc/src/tessera/proof/Tessera/HeteroSuperpage.lean) and [`Tile.lean`](file:///home/nyc/src/tessera/proof/Tessera/Tile.lean)), the project has lacked a live, executing witness of sub-KAU superpaging in action.

To ground the implementation pathways formulated in Section 8.3 of [`DESIGN-REVIEW.md`](file:///home/nyc/src/tessera/doc/DESIGN-REVIEW.md), this document provides a rigorous architectural audit of the candidate vanilla Linux RISC architectures (Alpha, SPARC, MIPS, LoongArch, RISC-V, ARM64) and evaluates how faithfully their hardware superpage mechanics are emulated in the QEMU source code ([`~/src/QEMU/`](file:///home/nyc/src/QEMU)).

---

## 2. Hardware Mechanics & Sprungweite Across Candidate Architectures

The term **Sprungweite** refers to the stride or jump factor in address-space bits ($\Delta \text{bits}$) between consecutive hardware superpage sizes supported by an architecture's MMU:
$$\text{Size}_{k+1} = \text{Size}_k \times 2^{\Delta \text{bits}}$$

The table below summarizes the geometric properties of the candidate architectures:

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

---

### 2.1 Alpha: DEC OSF/1 PALcode Granularity Hints

* **Base MMU Granularity ($M$):** $8\text{ KiB}$ ($2^{13}$, `MMUPAGE_SHIFT = 13`).
* **Hardware Translation Buffer (TB) Mechanics:**
  Alpha EV4/EV5/EV6/EV7 CPUs use software-assisted translation buffer filling via PALcode (`entMM`, `tb_fill`). The DEC OSF/1 / OpenVMS architecture defines the **Granularity Hint (GH)** field in bits `<6:5>` of the Translation Buffer / Level 3 PTE:
  * `GH = 00`: 1 page ($8\text{ KiB}$, $8 \times 8^0\text{ KiB}$)
  * `GH = 01`: 8 pages ($64\text{ KiB}$, $8 \times 8^1\text{ KiB}$) $\implies$ **$\text{Sprungweite} = 3$ bits** ($2^3 = 8\times$)
  * `GH = 10`: 64 pages ($512\text{ KiB}$, $8 \times 8^2\text{ KiB}$) $\implies$ **$\text{Sprungweite} = 3$ bits** ($2^3 = 8\times$)
  * `GH = 11`: 512 pages ($4096\text{ KiB} = 4\text{ MiB}$, $8 \times 8^3\text{ KiB}$) $\implies$ **$\text{Sprungweite} = 3$ bits** ($2^3 = 8\times$)
* **Sub-KAU Superpage Analysis under `PAGE_MMUSHIFT = 6`:**
  Under `PAGE_MMUSHIFT = 6`, the Linux Alpha KAU is:
  $$P = 8\text{ KiB} \times 2^6 = 512\text{ KiB} \quad (\text{PAGE\_SHIFT} = 19)$$
  Within a 512 KiB KAU ($P = 512\text{ KiB}$):
  * **$64\text{ KiB}$ (`GH = 01`)** is the **only sub-KAU superpage size** ($S < P$).
  * $512\text{ KiB}$ (`GH = 10`) corresponds to the whole KAU ($S = P$).
  * $4\text{ MiB}$ (`GH = 11`) corresponds to a large super-KAU superpage ($S > P$).
* **Linux Kernel Status:**
  In Linux Alpha PGCL ([commit `79bfb160aeb9`](file:///home/nyc/src/linux/arch/alpha/include/asm/pgtable.h#L65-L75)), vanilla Linux historically zeroed bits 5 and 6 (`0x0020` and `0x0040`). Supporting Alpha superpages requires defining:
  ```c
  #define _PAGE_GH_MASK   0x0060UL
  #define _PAGE_GH_64K    0x0020UL  /* GH = 01: 8 x 8K pages */
  #define _PAGE_GH_512K   0x0040UL  /* GH = 10: 64 x 8K pages */
  #define _PAGE_GH_4M     0x0060UL  /* GH = 11: 512 x 8K pages */
  ```

---

### 2.2 SPARC64: UltraSPARC Translation Table Entries (TTE)

* **Base MMU Granularity ($M$):** $8\text{ KiB}$ ($2^{13}$).
* **Hardware MMU Mechanics:**
  UltraSPARC (sun4u / sun4v) encodes the translation page size in the Translation Table Entry (TTE) bits `<62:61>`:
  * `00`: $8\text{ KiB}$
  * `01`: $64\text{ KiB}$ ($8\text{ KiB} \times 8$) $\implies$ **$\text{Sprungweite} = 3$ bits**
  * `10`: $512\text{ KiB}$ ($64\text{ KiB} \times 8$) $\implies$ **$\text{Sprungweite} = 3$ bits**
  * `11`: $4\text{ MiB}$ ($512\text{ KiB} \times 8$) $\implies$ **$\text{Sprungweite} = 3$ bits**
* **Sub-KAU Superpage Analysis under `PAGE_MMUSHIFT = 6`:**
  Under `PAGE_MMUSHIFT = 6`, KAU is $P = 8\text{ KiB} \times 2^6 = 512\text{ KiB}$.
  As with Alpha, the only sub-KAU superpage size ($S < P$) is **$64\text{ KiB}$**.

---

### 2.3 MIPS: CP0 `PageMask` and PageGrain

* **Base MMU Granularity ($M$):** $4\text{ KiB}$ in standard MIPS (or $1\text{ KiB}$ under PageGrain ESP mode).
* **Hardware MMU Mechanics:**
  MIPS utilizes a software-refilled dual-entry TLB. The CP0 `PageMask` register (bits `<28:13>`) configures the translation span of the entry:
  * **$\text{Sprungweite} = 2$ bits** ($4\times$ multiplier):
    $4\text{ KiB} \to 16\text{ KiB} \to 64\text{ KiB} \to 256\text{ KiB} \to 1\text{ MiB} \dots$
  * Dual-page mapping: Each entry contains an even page (`EntryLo0`) and odd page (`EntryLo1`), each sized to `PageMask`.
* **Sub-KAU Superpage Analysis under `PAGE_MMUSHIFT = 6`:**
  * **Standard 4 KiB Base ($M = 4\text{ KiB}$):**
    $P = 4\text{ KiB} \times 2^6 = 256\text{ KiB}$.
    Sub-KAU superpage sizes ($S < P$):
    * **$16\text{ KiB}$** (`PageMask = 0x06000`, 4 base pages)
    * **$64\text{ KiB}$** (`PageMask = 0x1e000`, 16 base pages)
  * **1 KiB PageGrain Base ($M = 1\text{ KiB}$):**
    $P = 1\text{ KiB} \times 2^6 = 64\text{ KiB}$.
    Sub-KAU superpage sizes ($S < P$):
    * **$4\text{ KiB}$**
    * **$16\text{ KiB}$**

---

### 2.4 LoongArch: Dual STLB/MTLB & `TLBIDX.PS`

* **Base MMU Granularity ($M$):** $4\text{ KiB}$ ($2^{12}$).
* **Hardware MMU Mechanics:**
  Documented in `/home/nyc/Dokumente/LoongArch3A5000.pdf` and [`arch/loongarch/include/asm/loongarch.h`](file:///home/nyc/src/linux/arch/loongarch/include/asm/loongarch.h#L1459-L1477):
  * **STLB (Split TLB):** High-capacity set-associative L1 TLB, locked globally to `CSR_STLBPGSIZE` (base page size).
  * **MTLB (Multiple-Page-Size TLB):** Fully-associative L2 TLB (typically 64 entries). **Each individual MTLB entry has its own independent page size field `TLBIDX.PS` (bits `<29:24>`).**
  * **Continuous Exponent Encoding:** Unlike MIPS (discrete powers of 4 bitmask), LoongArch encodes the binary shift ($\log_2(\text{size})$) directly:
    ```c
    #define PS_4K    0x0c  // 12 -> 4 KiB
    #define PS_8K    0x0d  // 13 -> 8 KiB
    #define PS_16K   0x0e  // 14 -> 16 KiB
    #define PS_32K   0x0f  // 15 -> 32 KiB
    #define PS_64K   0x10  // 16 -> 64 KiB
    #define PS_128K  0x11  // 17 -> 128 KiB
    #define PS_256K  0x12  // 18 -> 256 KiB
    ```
  * **$\text{Sprungweite} = 1$ bit ($2\times$ factor)!** Every single power of two is valid.
* **Sub-KAU Superpage Analysis:**
  Within a 64 KiB KAU ($P = 64\text{ KiB}, M = 4\text{ KiB}$), LoongArch can simultaneously form **8 KiB, 16 KiB, and 32 KiB sub-KAU superpages**, providing the most mathematically dense spectrum among all existing hardware architectures.

---

### 2.5 RISC-V: The `Svnapot` Extension

* **Specification:** Formally defined in [`~/src/riscv-isa-manual/src/priv/svnapot.adoc`](file:///home/nyc/src/riscv-isa-manual/src/priv/svnapot.adoc) (Section 7.1: *`Svnapot` Extension for NAPOT Translation Contiguity*).
* **Hardware Mechanics:**
  * Uses **bit 63 (`PTE.N`)** in Sv39, Sv48, and Sv57 leaf PTEs.
  * When `PTE.N = 1` at leaf level ($i = 0$):
    * The low bits of `ppn[0]` must follow the pattern `x xxxx 1000` (`napot_bits = 4`).
    * Encodes **exactly one leaf superpage size: $64\text{ KiB}$** ($16 \times 4\text{ KiB}$ contiguous pages).
    * All other leaf bit patterns are reserved and trigger a page-fault exception.
* **Sub-KAU Superpage Analysis under `PAGE_MMUSHIFT = 6`:**
  Under `PAGE_MMUSHIFT = 6`, KAU is $P = 4\text{ KiB} \times 2^6 = 256\text{ KiB}$.
  A 256 KiB KAU naturally accommodates **four $64\text{ KiB}$ `Svnapot` sub-KAU superpages**.

---

### 2.6 ARM64: The Contiguous Bit (`PTE_CONT`)

* **Base MMU Granularity ($M$):** $4\text{ KiB}$ ($2^{12}$).
* **Hardware Mechanics:**
  Bit 52 (`PTE_CONT`) in ARMv8-A PTEs signals that a block of 16 adjacent PTEs (for 4 KiB granule) or 32 adjacent PTEs (for 16 KiB granule) map a contiguous virtual-to-physical range.
* **Sub-KAU Analysis:**
  16 contiguous 4 KiB pages form a **$64\text{ KiB}$ contiguous superpage**.
  Under $P = 64\text{ KiB}$, the entire KAU forms one `contpte`. Under $P = 256\text{ KiB}$ (`PAGE_MMUSHIFT = 6`), four $64\text{ KiB}$ `contpte` superpages reside within the KAU.

---

## 3. In-Depth QEMU Source Audit (`~/src/QEMU/`)

We audited the implementation of these MMUs in the local QEMU tree to assess which architectures can immediately host a live running witness of sub-KAU superpaging.

---

### 3.1 Alpha (`target/alpha/`): UNSUPPORTED in Vanilla QEMU

* **Audit Target:** [`target/alpha/helper.c`](file:///home/nyc/src/QEMU/target/alpha/helper.c#L254-L332)
* **Finding:** In `get_physical_address()` and `alpha_cpu_tlb_fill()`, QEMU correctly walks the 3-level page table, but **completely ignores the Granularity Hint bits (GH, bits `<6:5>`) of `L3pte`**.
* **Code Trace:**
  ```c
  /* target/alpha/helper.c:262 */
  phys = L3pte >> 32 << TARGET_PAGE_BITS;
  ...
  /* target/alpha/helper.c:330 */
  tlb_set_page(cs, addr & TARGET_PAGE_MASK, phys & TARGET_PAGE_MASK,
               prot, mmu_idx, TARGET_PAGE_SIZE);
  ```
* **Impact:** Any guest OS or bare-metal payload that sets `GH = 01` (64 KiB) or `GH = 10` (512 KiB) will have those bits ignored by QEMU. QEMU forces a uniform $8\text{ KiB}$ translation.
* **Remediation Patch (~15 LOC in `target/alpha/helper.c`):**
  ```c
  /* Extract Granularity Hint: GH=0 (8K), GH=1 (64K), GH=2 (512K), GH=3 (4M) */
  unsigned int gh = (L3pte >> 5) & 3;
  size_t pg_size = TARGET_PAGE_SIZE << (3 * gh);
  uint64_t pg_mask = ~(pg_size - 1);

  tlb_set_page(cs, addr & pg_mask, phys & pg_mask, prot, mmu_idx, pg_size);
  ```
  *Until this patch is applied to QEMU, live observation of Alpha sub-KAU superpaging in QEMU is blocked.*

---

### 3.2 MIPS (`target/mips/`): Full Architectural Support (+ PageGrain)

* **Audit Target:** [`target/mips/tcg/system/tlb_helper.c`](file:///home/nyc/src/QEMU/target/mips/tcg/system/tlb_helper.c#L404-L440)
* **Finding:** QEMU fully models the CP0 `PageMask` register. In `r4k_map_address()`:
  ```c
  target_ulong mask = tlb->PageMask | ~(TARGET_PAGE_MASK << 1);
  target_ulong tag = address & ~mask;
  target_ulong VPN = tlb->VPN & ~mask;
  ...
  int n = !!(address & mask & ~(mask >> 1));
  *physical = tlb->PFN[n] | (address & (mask >> 1));
  ```
  Every valid `PageMask` size ($4\text{ KiB}, 16\text{ KiB}, 64\text{ KiB}, 256\text{ KiB}\dots$) is dynamically matched against virtual addresses. Setting `PageMask = 0x6000` (16 KiB) or `0x1e000` (64 KiB) maps both even and odd pages as superpages with zero TLB refill misses across the span.
* **PageGrain 1 KiB Branch:**
  On the local QEMU branch [`nadia.chambers/page-grain-001`](file:///home/nyc/src/QEMU), the vanilla restriction `/* 1k pages are not supported */` has been removed. Full PageGrain ESP mode is implemented:
  ```c
  target_ulong mask = tlb->PageMask | 0x7FFu; /* MD00091 §9.14 ESP support */
  *page_size = (mask + 1) >> 1;
  ```
* **Status:** **First-Class / Verified.**

---

### 3.3 LoongArch (`target/loongarch/`): Full Architectural Dual-TLB Support

* **Audit Target:** [`target/loongarch/tcg/tlb_helper.c`](file:///home/nyc/src/QEMU/target/loongarch/tcg/tlb_helper.c#L266-L280) and [`target/loongarch/cpu.c`](file:///home/nyc/src/QEMU/target/loongarch/cpu.c#L390)
* **Finding:**
  1. QEMU explicitly emulates the **STLB / MTLB split**:
     - Standard page size (`stlb_ps`) entries populate the 2048-entry STLB.
     - Superpage entries (`pagesize != stlb_ps`) are routed into the fully-associative MTLB (`LOONGARCH_STLB` .. `LOONGARCH_TLB_MAX`).
  2. In `target/loongarch/cpu.c`:
     ```c
     env->CSR_PRCFG2 = 0x3ffff000;
     ```
     Bits 12 through 29 are enabled. Every power-of-two page size from **$4\text{ KiB}$ ($2^{12}$) through $512\text{ MiB}$ ($2^{29}$)** is recognized as valid by `check_ps()`.
  3. Address translation in `tlb_helper.c` dynamically shifts and masks by each entry's `tlb_ps`:
     ```c
     tlb_ps = FIELD_EX64(tlb->tlb_misc, TLB_MISC, PS);
     compare_shift = tlb_ps + 1 - R_TLB_MISC_VPPN_SHIFT;
     vpn = (vaddr & TARGET_VIRT_MASK) >> (tlb_ps + 1);
     if (vpn == (tlb_vppn >> compare_shift)) { return tlb; }
     ```
* **Status:** **First-Class / Highest Density.**

---

### 3.4 RISC-V (`target/riscv/`): Full Architectural Support for `Svnapot`

* **Audit Target:** [`target/riscv/cpu_helper.c`](file:///home/nyc/src/QEMU/target/riscv/cpu_helper.c#L1824-L1835)
* **Finding:** When `-cpu ...,svnapot=true` is enabled:
  ```c
  if (riscv_cpu_cfg(env)->ext_svnapot && (pte & PTE_N)) {
      napot_bits = ctzl(ppn) + 1;
      if ((i != (levels - 1)) || (napot_bits != 4)) {
          return TRANSLATE_FAIL;
      }
  }
  napot_mask = (1 << napot_bits) - 1;
  *physical = (((ppn & ~napot_mask) | (vpn & napot_mask) | ...) << PGSHIFT) ...;
  ```
  QEMU strictly validates `napot_bits == 4` ($64\text{ KiB}$) at leaf level, faults on non-compliant encodings, and dynamically substitutes the lower 4 bits of `vpn` into `ppn`.
* **Status:** **First-Class / Verified.**

---

### 3.5 SPARC64 (`target/sparc/`): Architectural Match with Host SoftMMU Slicing

* **Audit Target:** [`target/sparc/mmu_helper.c`](file:///home/nyc/src/QEMU/target/sparc/mmu_helper.c#L496-L734)
* **Finding:**
  1. **Guest Architectural Level:** QEMU fully models the 64-entry UltraSPARC DTLB/ITLB and evaluates the size mask from TTE bits `<62:61>`:
     ```c
     uint64_t mask = -(8192ULL << 3 * TTE_PGSIZE(tlb->tte));
     *physical = ((tlb->tte & mask) | (address & ~mask)) & 0x1ffffffe000ULL;
     ```
     All four sizes ($8\text{ KiB}, 64\text{ KiB}, 512\text{ KiB}, 4\text{ MiB}$) correctly hit in the guest TLB. Guest software experiences zero spurious TLB misses across a 64 KiB superpage.
  2. **Host SoftMMU Level:** In `mmu_helper.c:734`:
     ```c
     /* ??? We treat everything as a small page, then explicitly flush
        everything when an entry is evicted. */
     full->lg_page_size = TARGET_PAGE_BITS; // 8 KiB
     ```
     QEMU's internal host TCG acceleration cache slices the superpage into 8 KiB entries.
* **Status:** **Functionally Sound in Guest (SoftMMU Sliced).**

---

### 3.6 ARM64 (`target/arm/`): TCG Advisory Hint Behavior

* **Audit Target:** [`target/arm/ptw.c`](file:///home/nyc/src/QEMU/target/arm/ptw.c)
* **Finding:** The ARMv8-A `PTE_CONT` bit (bit 52) is an advisory hardware hint. QEMU's TCG translation engine does not simulate microarchitectural TLB coalescence or hit/miss performance counters for MMU translations. Setting `PTE_CONT` has no functional effect in QEMU.
* **Status:** **Advisory Only (No Observable Traps).**

---

## 4. Synthesis: Architecture Selection Matrix for Live Observation

| Target Architecture | Candidate Sub-KAU Sizes | QEMU Emulation Status | Source File Reference | Recommendation for Strategy 1 Micro-Harness |
|---|---|---|---|---|
| **MIPS64** | 16 KiB, 64 KiB (or 4K, 16K with PageGrain) | **Full hardware TLB emulation** (`PageMask`) | [`target/mips/tcg/system/tlb_helper.c`](file:///home/nyc/src/QEMU/target/mips/tcg/system/tlb_helper.c#L404) | **Primary Target (Multi-tier $16\text{K} \to 64\text{K}$)** |
| **LoongArch64** | 8 KiB, 16 KiB, 32 KiB, 64 KiB, 128 KiB | **Full MTLB emulation** (`0x3ffff000` bitmask) | [`target/loongarch/tcg/tlb_helper.c`](file:///home/nyc/src/QEMU/target/loongarch/tcg/tlb_helper.c#L266) | **Highest Density Alternative (Step of 1 bit)** |
| **RISC-V** | 64 KiB (`Svnapot`) | **Full `PTE.N` validation & translation** | [`target/riscv/cpu_helper.c`](file:///home/nyc/src/QEMU/target/riscv/cpu_helper.c#L1824) | **Standardized RISC Target (`-cpu ...,svnapot=true`)** |
| **SPARC64** | 64 KiB | **Full guest TLB match** (softmmu sliced to 8K) | [`target/sparc/mmu_helper.c`](file:///home/nyc/src/QEMU/target/sparc/mmu_helper.c#L496) | **Good Secondary (Observable via guest TLB counters)** |
| **Alpha** | 64 KiB | **IGNORED in QEMU** (Hardcoded 8 KiB) | [`target/alpha/helper.c`](file:///home/nyc/src/QEMU/target/alpha/helper.c#L330) | **Blocked until QEMU 15-LOC patch applied** |
| **ARM64** | 64 KiB (`PTE_CONT`) | **Advisory bit ignored by TCG** | [`target/arm/ptw.c`](file:///home/nyc/src/QEMU/target/arm/ptw.c) | **Unsuitable for QEMU trap-counter observation** |

---

## 5. Strategic Implementation Roadmap for Live Observation

1. **Strategy 1 Micro-Harness Target Selection:**
   * **Primary Target:** **MIPS64** on `qemu-system-mips64`.
     - Uses standard CP0 `PageMask` (`0x00000` for 4 KiB, `0x06000` for 16 KiB, `0x1e000` for 64 KiB).
     - Allows direct demonstration of the **two-tier sub-KAU lattice**: $4\text{ KiB} \to 16\text{ KiB} \to 64\text{ KiB}$ inside a single $256\text{ KiB}$ KAU.
     - On the `nadia.chambers/page-grain-001` branch, it also demonstrates $1\text{ KiB} \to 4\text{ KiB} \to 16\text{ KiB}$ under VAX-like pressure.
   * **Secondary Target:** **RISC-V `Svnapot`** on `qemu-system-riscv64`.
     - Direct demonstration of $4\text{ KiB} \to 64\text{ KiB}$ promotion by toggling `PTE.N` (bit 63) and setting `ppn[0] = 0b1000`.
2. **QEMU Alpha Unblocking Patch:**
   * Author a small patch to `target/alpha/helper.c` in `~/src/QEMU/` extracting `GH` bits `<6:5>` of `L3pte` and passing the scaled page size to `tlb_set_page()`.
   * This unblocks Alpha as the simplest single-sub-KAU ($64\text{ KiB}$) observation vehicle.
3. **Formal Model Correlation:**
   * Validate that the physical allocation constraints ($P = c \cdot M$) enforced by the micro-harness satisfy Lean 4's `Tessera.Tile.promoted_valid` and `Tessera.HeteroSuperpage.sound` theorems.
