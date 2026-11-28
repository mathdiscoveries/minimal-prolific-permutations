/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinimalProlific.EvenStrips
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic

/-!
# Proposition 4: Torus-Separated Even-`k` Classification (`MinimalProlific.EvenTorusClassification`)

Pure-kernel Lean 4 formalization of Proposition 4 (`prop:even-torus`) for every even
`k = 2r - 2 ≥ 2` (`r ≥ 2`, `N = 2r^2`, `n = 2r^2 - 1`, `d = 2r`):

1. **Discrete 2D Integer Square-Tiling Dichotomy (`square_tiling_dichotomy`):**
   Every tiling of `ℤ × ℤ` by translates `s + [0, L) × [0, L)` (`L > 0`) is invariant either
   under `(L, 0)` (horizontal strips) or under `(0, L)` (vertical columns). Proved directly by
   elementary integer ping-pong induction with zero measure theory.
2. **Rotated Square Tiling (`rotSet_isSquareTiling`):**
   If `w : Equiv.Perm (Fin (2r^2 - 1))` has torus lift `T = (P(w) ∪ {(0, 0)}) + N ℤ^2` with
   pairwise `L₁` separation `≥ 2r`, then in rotated coordinates `(u, v) = (x + y, x - y)` the
   `2r × 2r` half-open integer squares anchored at `S = rotPt '' T` tile `ℤ × ℤ` exactly.
3. **Exact Classification & Count (`even_torus_separated_classification`, `even_torus_separated_card`):**
   `w` is torus-separated iff `w = stripPerm r hr π` or `w = stripPermMirror r hr π` for some
   `π : Equiv.Perm (Fin (r - 1))` (equivalently `IsEvenStripPerm r w ∨ IsEvenStripPermMirror r w`),
   yielding exactly `2 * (r - 1)!` torus-separated permutations of `Fin (2r^2 - 1)`.
-/

@[expose] public section

namespace MinimalProlific

/-! ## Section 1: Discrete 2D Integer Square-Tiling Dichotomy -/

/-- Half-open `L × L` integer square `[s.1, s.1 + L) × [s.2, s.2 + L)`. -/
def intSquare (L : ℤ) (s : ℤ × ℤ) : Set (ℤ × ℤ) :=
  { z | s.1 ≤ z.1 ∧ z.1 < s.1 + L ∧ s.2 ≤ z.2 ∧ z.2 < s.2 + L }

/-- A set `S ⊆ ℤ × ℤ` tiles `ℤ × ℤ` by `L × L` integer squares iff the translates
`intSquare L s` (`s ∈ S`) are pairwise disjoint and cover all of `ℤ × ℤ`. -/
def IsSquareTiling (L : ℤ) (S : Set (ℤ × ℤ)) : Prop :=
  (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint (intSquare L s₁) (intSquare L s₂)) ∧
  (∀ z : ℤ × ℤ, ∃ s ∈ S, z ∈ intSquare L s)

theorem IsSquareTiling.eq_of_mem {L : ℤ} {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {s₁ s₂ z : ℤ × ℤ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hz₁ : z ∈ intSquare L s₁) (hz₂ : z ∈ intSquare L s₂) : s₁ = s₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hT.1 s₁ hs₁ s₂ hs₂ hne) hz₁ hz₂

theorem IsSquareTiling.swap {L : ℤ} {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S) :
    IsSquareTiling L (Prod.swap '' S) := by
  constructor
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hne' : s₁ ≠ s₂ := fun h => hne (by rw [h])
    have hz₁' : Prod.swap z ∈ intSquare L s₁ := by
      rcases hz₁ with ⟨h1, h2, h3, h4⟩
      exact ⟨h3, h4, h1, h2⟩
    have hz₂' : Prod.swap z ∈ intSquare L s₂ := by
      rcases hz₂ with ⟨h1, h2, h3, h4⟩
      exact ⟨h3, h4, h1, h2⟩
    exact Set.disjoint_left.mp (hT.1 s₁ hs₁ s₂ hs₂ hne') hz₁' hz₂'
  · intro z
    obtain ⟨s, hs, hzs⟩ := hT.2 (Prod.swap z)
    refine ⟨Prod.swap s, ⟨s, hs, rfl⟩, ?_⟩
    rcases hzs with ⟨h1, h2, h3, h4⟩
    exact ⟨h3, h4, h1, h2⟩

/-- Any 1D tiling of `ℤ` by half-open intervals `[a, a + L)` (`L > 0`) is `L`-periodic. -/
private theorem oneD_tiling_periodic {L : ℤ} (hL : 0 < L) {V : Set ℤ}
    (hdisj : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∀ y : ℤ, ¬(a ≤ y ∧ y < a + L ∧ b ≤ y ∧ y < b + L))
    (hcov : ∀ y : ℤ, ∃ a ∈ V, a ≤ y ∧ y < a + L)
    {v₀ : ℤ} (hv₀ : v₀ ∈ V) :
    ∀ k : ℤ, v₀ + k * L ∈ V := by
  intro k
  refine Int.induction_on k ?_ ?_ ?_
  · simpa using hv₀
  · intro n ih
    set a : ℤ := v₀ + (n : ℤ) * L
    obtain ⟨y', hy', h1, h2⟩ := hcov (a + L)
    have heq : y' = a + L := by
      by_contra hne
      have hlt : y' < a + L := by omega
      exact hdisj a ih y' hy' (by omega) y' ⟨by omega, hlt, le_refl y', by omega⟩
    have htarget : v₀ + ((n : ℤ) + 1) * L = a + L := by simp only [a]; ring
    rw [htarget, ← heq]
    exact hy'
  · intro n ih
    set a : ℤ := v₀ + (-(n : ℤ)) * L
    obtain ⟨y', hy', h1, h2⟩ := hcov (a - 1)
    have heq : y' = a - L := by
      by_contra hne
      have hgt : a - L < y' := by omega
      exact hdisj a ih y' hy' (by omega) a ⟨le_refl a, by omega, by omega, by omega⟩
    have htarget : v₀ + (-(n : ℤ) - 1) * L = a - L := by simp only [a]; ring
    rw [htarget, ← heq]
    exact hy'

/-- Column `u` is a full vertical stack of `L × L` tiles in `S`. -/
def IsFullCol (L : ℤ) (S : Set (ℤ × ℤ)) (u : ℤ) : Prop :=
  ∃ v : ℤ, ∀ k : ℤ, (u, v + k * L) ∈ S

theorem IsFullCol.covers {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} {u : ℤ}
    (hcol : IsFullCol L S u) {z : ℤ × ℤ} (hx1 : u ≤ z.1) (hx2 : z.1 < u + L) :
    ∃ v : ℤ, (u, v) ∈ S ∧ z ∈ intSquare L (u, v) := by
  obtain ⟨v₀, hv₀⟩ := hcol
  let k : ℤ := (z.2 - v₀) / L
  have hmod_nn : 0 ≤ (z.2 - v₀) % L := Int.emod_nonneg _ hL.ne'
  have hmod_lt : (z.2 - v₀) % L < L := Int.emod_lt_of_pos _ hL
  have hdiv : (z.2 - v₀) % L + L * k = z.2 - v₀ := Int.emod_add_mul_ediv (z.2 - v₀) L
  refine ⟨v₀ + k * L, hv₀ k, hx1, hx2, ?_, ?_⟩ <;> linarith

theorem IsFullCol.next {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u : ℤ} (hcol : IsFullCol L S u) : IsFullCol L S (u + L) := by
  have hcov : ∀ y : ℤ, ∃ v : ℤ, (u + L, v) ∈ S ∧ v ≤ y ∧ y < v + L := by
    intro y
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u + L, y)
    have hsx : s.1 = u + L := by
      by_contra hne
      have hlt : s.1 < u + L := by omega
      obtain ⟨w, hw, hzw⟩ := hcol.covers hL (z := (s.1, y)) (by omega) hlt
      have hzs : (s.1, y) ∈ intSquare L s := ⟨le_refl _, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem hs hw hzs hzw
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    exact ⟨s.2, hsx ▸ hs, hy1, hy2⟩
  obtain ⟨v₀, hv₀, _, _⟩ := hcov 0
  refine ⟨v₀, oneD_tiling_periodic hL (V := { v : ℤ | (u + L, v) ∈ S }) ?_ hcov hv₀⟩
  intro a ha b hb hab y ⟨h1, h2, h3, h4⟩
  have heq := hT.eq_of_mem ha hb
    (z := (u + L, y)) ⟨le_refl _, by omega, h1, h2⟩ ⟨le_refl _, by omega, h3, h4⟩
  exact hab (congrArg Prod.snd heq)

theorem IsFullCol.prev {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u : ℤ} (hcol : IsFullCol L S u) : IsFullCol L S (u - L) := by
  have hcov : ∀ y : ℤ, ∃ v : ℤ, (u - L, v) ∈ S ∧ v ≤ y ∧ y < v + L := by
    intro y
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u - 1, y)
    have hsx : s.1 = u - L := by
      by_contra hne
      have hgt : u - L < s.1 := by omega
      obtain ⟨w, hw, hzw⟩ := hcol.covers hL (z := (u, y)) (le_refl u) (by omega)
      have hzs : (u, y) ∈ intSquare L s := ⟨by omega, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem hs hw hzs hzw
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    exact ⟨s.2, hsx ▸ hs, hy1, hy2⟩
  obtain ⟨v₀, hv₀, _, _⟩ := hcov 0
  refine ⟨v₀, oneD_tiling_periodic hL (V := { v : ℤ | (u - L, v) ∈ S }) ?_ hcov hv₀⟩
  intro a ha b hb hab y ⟨h1, h2, h3, h4⟩
  have heq := hT.eq_of_mem ha hb
    (z := (u - L, y)) ⟨le_refl _, by omega, h1, h2⟩ ⟨le_refl _, by omega, h3, h4⟩
  exact hab (congrArg Prod.snd heq)

theorem IsFullCol.all_cols {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u₀ : ℤ} (hcol : IsFullCol L S u₀) (m : ℤ) : IsFullCol L S (u₀ + m * L) := by
  refine Int.induction_on m ?_ ?_ ?_
  · simpa using hcol
  · intro n ih
    have htarget : u₀ + ((n : ℤ) + 1) * L = (u₀ + (n : ℤ) * L) + L := by ring
    rw [htarget]
    exact ih.next hL hT
  · intro n ih
    have htarget : u₀ + (-(n : ℤ) - 1) * L = (u₀ + (-(n : ℤ)) * L) - L := by ring
    rw [htarget]
    exact ih.prev hL hT

theorem IsFullCol.mem_col_exists {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u₀ : ℤ} (hcol : IsFullCol L S u₀) {s : ℤ × ℤ} (hs : s ∈ S) :
    ∃ m : ℤ, s.1 = u₀ + m * L := by
  let m : ℤ := (s.1 - u₀) / L
  have hmod_nn : 0 ≤ (s.1 - u₀) % L := Int.emod_nonneg _ hL.ne'
  have hmod_lt : (s.1 - u₀) % L < L := Int.emod_lt_of_pos _ hL
  have hdiv : (s.1 - u₀) % L + L * m = s.1 - u₀ := Int.emod_add_mul_ediv (s.1 - u₀) L
  obtain ⟨w, hw, hzw⟩ := (hcol.all_cols hL hT m).covers hL (z := s) (by linarith) (by linarith)
  have hzs : s ∈ intSquare L s := ⟨le_refl _, by omega, le_refl _, by omega⟩
  have heq := hT.eq_of_mem hs hw hzs hzw
  exact ⟨m, congrArg Prod.fst heq⟩

theorem IsFullCol.vertical_periodic {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)}
    (hT : IsSquareTiling L S) {u₀ : ℤ} (hcol : IsFullCol L S u₀) :
    ∀ s : ℤ × ℤ, s ∈ S ↔ (s.1, s.2 + L) ∈ S := by
  have hshift : ∀ s ∈ S, (s.1, s.2 + L) ∈ S ∧ (s.1, s.2 - L) ∈ S := by
    intro s hs
    obtain ⟨m, hm⟩ := hcol.mem_col_exists hL hT hs
    obtain ⟨v₀, hv₀⟩ := hcol.all_cols hL hT m
    let k : ℤ := (s.2 - v₀) / L
    have hmod_nn : 0 ≤ (s.2 - v₀) % L := Int.emod_nonneg _ hL.ne'
    have hmod_lt : (s.2 - v₀) % L < L := Int.emod_lt_of_pos _ hL
    have hdiv : (s.2 - v₀) % L + L * k = s.2 - v₀ := Int.emod_add_mul_ediv (s.2 - v₀) L
    have hmem : (s.1, v₀ + k * L) ∈ S := hm ▸ hv₀ k
    have hz1 : s ∈ intSquare L s := ⟨le_refl _, by omega, le_refl _, by omega⟩
    have hz2 : s ∈ intSquare L (s.1, v₀ + k * L) := ⟨le_refl _, by omega, by linarith, by linarith⟩
    have hs2 : s.2 = v₀ + k * L := congrArg Prod.snd (hT.eq_of_mem hs hmem hz1 hz2)
    constructor
    · have h1 : s.2 + L = v₀ + (k + 1) * L := by rw [hs2]; ring
      rw [h1, hm]; exact hv₀ (k + 1)
    · have h2 : s.2 - L = v₀ + (k - 1) * L := by rw [hs2]; ring
      rw [h2, hm]; exact hv₀ (k - 1)
  intro s
  constructor
  · intro hs; exact (hshift s hs).1
  · intro hs
    have hprev := (hshift (s.1, s.2 + L) hs).2
    simpa using hprev

/-- Ping-pong step upward from a vertically misaligned adjacent pair of tiles. -/
private theorem pingpong_up {L : ℤ} (_hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u₀ a b : ℤ} (ha : (u₀, a) ∈ S) (hb : (u₀ + L, b) ∈ S) (hba : b < a) (hab : a < b + L) :
    (u₀, a + L) ∈ S ∧ (u₀ + L, b + L) ∈ S := by
  -- First, the tile covering (u₀ + L, b + L) must be (u₀ + L, b + L).
  have hb' : (u₀ + L, b + L) ∈ S := by
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u₀ + L, b + L)
    have hsx : s.1 = u₀ + L := by
      by_contra hne
      have hlt : s.1 < u₀ + L := by omega
      have hz1 : (s.1, b + L) ∈ intSquare L (u₀, a) := ⟨by omega, hlt, by omega, by omega⟩
      have hz2 : (s.1, b + L) ∈ intSquare L s := ⟨le_refl _, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem ha hs hz1 hz2
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    have hsy : s.2 = b + L := by
      by_contra hne
      have hlt : s.2 < b + L := by omega
      have hz1 : (u₀ + L, s.2) ∈ intSquare L (u₀ + L, b) := ⟨le_refl _, by omega, by omega, hlt⟩
      have hz2 : (u₀ + L, s.2) ∈ intSquare L s := ⟨by omega, by omega, le_refl _, by omega⟩
      have heq := hT.eq_of_mem hb hs hz1 hz2
      have := congrArg Prod.snd heq
      dsimp only at this
      omega
    have hseq : s = (u₀ + L, b + L) := Prod.ext hsx hsy
    rwa [← hseq]
  -- Next, the tile covering (u₀ + L - 1, a + L) must be (u₀, a + L).
  have ha' : (u₀, a + L) ∈ S := by
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u₀ + L - 1, a + L)
    have hsx : s.1 = u₀ := by
      by_contra hne
      have hgt : u₀ < s.1 := by omega
      have hz1 : (u₀ + L, a + L) ∈ intSquare L (u₀ + L, b + L) :=
        ⟨le_refl _, by omega, by omega, by omega⟩
      have hz2 : (u₀ + L, a + L) ∈ intSquare L s := ⟨by omega, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem hb' hs hz1 hz2
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    have hsy : s.2 = a + L := by
      by_contra hne
      have hlt : s.2 < a + L := by omega
      have hz1 : (u₀, s.2) ∈ intSquare L (u₀, a) := ⟨le_refl _, by omega, by omega, hlt⟩
      have hz2 : (u₀, s.2) ∈ intSquare L s := ⟨by omega, by omega, le_refl _, by omega⟩
      have heq := hT.eq_of_mem ha hs hz1 hz2
      have := congrArg Prod.snd heq
      dsimp only at this
      omega
    have hseq : s = (u₀, a + L) := Prod.ext hsx hsy
    rwa [← hseq]
  exact ⟨ha', hb'⟩

/-- Ping-pong step downward from a vertically misaligned adjacent pair of tiles. -/
private theorem pingpong_down {L : ℤ} (_hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S)
    {u₀ a b : ℤ} (ha : (u₀, a) ∈ S) (hb : (u₀ + L, b) ∈ S) (hba : b < a) (hab : a < b + L) :
    (u₀, a - L) ∈ S ∧ (u₀ + L, b - L) ∈ S := by
  -- First, the tile covering (u₀ + L - 1, a - 1) must be (u₀, a - L).
  have ha' : (u₀, a - L) ∈ S := by
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u₀ + L - 1, a - 1)
    have hsx : s.1 = u₀ := by
      by_contra hne
      have hgt : u₀ < s.1 := by omega
      have hz1 : (u₀ + L, a - 1) ∈ intSquare L (u₀ + L, b) :=
        ⟨le_refl _, by omega, by omega, by omega⟩
      have hz2 : (u₀ + L, a - 1) ∈ intSquare L s := ⟨by omega, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem hb hs hz1 hz2
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    have hsy : s.2 = a - L := by
      by_contra hne
      have hgt : a - L < s.2 := by omega
      have hz1 : (u₀, a) ∈ intSquare L (u₀, a) := ⟨le_refl _, by omega, le_refl _, by omega⟩
      have hz2 : (u₀, a) ∈ intSquare L s := ⟨by omega, by omega, by omega, by omega⟩
      have heq := hT.eq_of_mem ha hs hz1 hz2
      have := congrArg Prod.snd heq
      dsimp only at this
      omega
    have hseq : s = (u₀, a - L) := Prod.ext hsx hsy
    rwa [← hseq]
  -- Next, the tile covering (u₀ + L, b - 1) must be (u₀ + L, b - L).
  have hb' : (u₀ + L, b - L) ∈ S := by
    obtain ⟨s, hs, hx1, hx2, hy1, hy2⟩ := hT.2 (u₀ + L, b - 1)
    have hsx : s.1 = u₀ + L := by
      by_contra hne
      have hlt : s.1 < u₀ + L := by omega
      have hz1 : (s.1, b - 1) ∈ intSquare L (u₀, a - L) := ⟨by omega, hlt, by omega, by omega⟩
      have hz2 : (s.1, b - 1) ∈ intSquare L s := ⟨le_refl _, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem ha' hs hz1 hz2
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
    have hsy : s.2 = b - L := by
      by_contra hne
      have hgt : b - L < s.2 := by omega
      have hz1 : (u₀ + L, b) ∈ intSquare L (u₀ + L, b) :=
        ⟨le_refl _, by omega, le_refl _, by omega⟩
      have hz2 : (u₀ + L, b) ∈ intSquare L s := ⟨by omega, by omega, by omega, by omega⟩
      have heq := hT.eq_of_mem hb hs hz1 hz2
      have := congrArg Prod.snd heq
      dsimp only at this
      omega
    have hseq : s = (u₀ + L, b - L) := Prod.ext hsx hsy
    rwa [← hseq]
  exact ⟨ha', hb'⟩

private theorem misaligned_imp_fullCol {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)}
    (hT : IsSquareTiling L S) {u₀ v₀ v₁ : ℤ}
    (h0 : (u₀, v₀) ∈ S) (h1 : (u₀ + L, v₁) ∈ S) (hlo : v₁ < v₀) (hhi : v₀ < v₁ + L) :
    IsFullCol L S u₀ := by
  have hall : ∀ k : ℤ, (u₀, v₀ + k * L) ∈ S ∧ (u₀ + L, v₁ + k * L) ∈ S := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · simpa using ⟨h0, h1⟩
    · intro n ⟨iha, ihb⟩
      have hstep := pingpong_up hL hT iha ihb (by linarith) (by linarith)
      have ha : v₀ + ((n : ℤ) + 1) * L = (v₀ + (n : ℤ) * L) + L := by ring
      have hb : v₁ + ((n : ℤ) + 1) * L = (v₁ + (n : ℤ) * L) + L := by ring
      rw [ha, hb]
      exact hstep
    · intro n ⟨iha, ihb⟩
      have hstep := pingpong_down hL hT iha ihb (by linarith) (by linarith)
      have ha : v₀ + (-(n : ℤ) - 1) * L = (v₀ + (-(n : ℤ)) * L) - L := by ring
      have hb : v₁ + (-(n : ℤ) - 1) * L = (v₁ + (-(n : ℤ)) * L) - L := by ring
      rw [ha, hb]
      exact hstep
  exact ⟨v₀, fun k => (hall k).1⟩

/-- **Discrete 2D Integer Square-Tiling Dichotomy:**
Every tiling `S ⊆ ℤ × ℤ` of `ℤ × ℤ` by translates `[0, L) × [0, L)` (`L > 0`) is either
horizontally `L`-periodic (`(L, 0)`-invariant) or vertically `L`-periodic (`(0, L)`-invariant). -/
theorem square_tiling_dichotomy {L : ℤ} (hL : 0 < L) {S : Set (ℤ × ℤ)} (hT : IsSquareTiling L S) :
    (∀ s : ℤ × ℤ, s ∈ S ↔ (s.1 + L, s.2) ∈ S) ∨
    (∀ s : ℤ × ℤ, s ∈ S ↔ (s.1, s.2 + L) ∈ S) := by
  by_cases hH : ∀ s : ℤ × ℤ, s ∈ S ↔ (s.1 + L, s.2) ∈ S
  · exact Or.inl hH
  · right
    -- Extract a tile `t ∈ S` whose right neighbor `(t.1 + L, t.2)` is not in `S`.
    have hex : ∃ t ∈ S, (t.1 + L, t.2) ∉ S := by
      by_contra hnone
      push Not at hnone
      apply hH
      intro s
      constructor
      · exact hnone s
      · intro hsR
        by_contra hsnot
        obtain ⟨t, ht, hx1, hx2, hy1, hy2⟩ := hT.2 (s.1 + L - 1, s.2)
        have htx : t.1 = s.1 := by
          by_contra hne
          have hgt : s.1 < t.1 := by omega
          have hz1 : (s.1 + L, s.2) ∈ intSquare L (s.1 + L, s.2) :=
            ⟨le_refl _, by omega, le_refl _, by omega⟩
          have hz2 : (s.1 + L, s.2) ∈ intSquare L t := ⟨by omega, by omega, hy1, hy2⟩
          have heq := hT.eq_of_mem hsR ht hz1 hz2
          have := congrArg Prod.fst heq
          dsimp only at this
          omega
        have hty : t.2 ≠ s.2 := by
          intro h; apply hsnot; rwa [← Prod.ext htx h]
        have htR : (t.1 + L, t.2) ∈ S := hnone t ht
        rw [htx] at htR
        have hz1 : (s.1 + L, s.2) ∈ intSquare L (s.1 + L, s.2) :=
          ⟨le_refl _, by omega, le_refl _, by omega⟩
        have hz2 : (s.1 + L, s.2) ∈ intSquare L (s.1 + L, t.2) :=
          ⟨le_refl _, by omega, hy1, hy2⟩
        have heq := hT.eq_of_mem hsR htR hz1 hz2
        exact hty (congrArg Prod.snd heq).symm
    obtain ⟨t, ht, htnot⟩ := hex
    obtain ⟨s₁, hs₁, hx1, hx2, hy1, hy2⟩ := hT.2 (t.1 + L, t.2)
    have hs₁x : s₁.1 = t.1 + L := by
      by_contra hne
      have hlt : s₁.1 < t.1 + L := by omega
      have hz1 : (s₁.1, t.2) ∈ intSquare L t := ⟨by omega, hlt, le_refl _, by omega⟩
      have hz2 : (s₁.1, t.2) ∈ intSquare L s₁ := ⟨le_refl _, by omega, hy1, hy2⟩
      have heq := hT.eq_of_mem ht hs₁ hz1 hz2
      have := congrArg Prod.fst heq
      omega
    have hs₁y : s₁.2 < t.2 := by
      by_contra hge
      have heq : s₁ = (t.1 + L, t.2) := Prod.ext hs₁x (by omega)
      exact htnot (heq ▸ hs₁)
    have hcol : IsFullCol L S t.1 :=
      misaligned_imp_fullCol hL hT (u₀ := t.1) (v₀ := t.2) (v₁ := s₁.2)
        ht (hs₁x ▸ hs₁) hs₁y hy2
    exact hcol.vertical_periodic hL hT

/-! ## Section 2: Torus Lift, Rotated Coordinates, and Exact Tiling -/

/-- Torus lift `T = (P(w) ∪ {(0, 0)}) + (2r^2) ℤ^2` of an even-`k` permutation plot. -/
def torusCentersEven (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) : Set (ℤ × ℤ) :=
  { c | ∃ q ∈ insert (0, 0) (plotSet w), ∃ a b : ℤ,
    c = (q.1 + a * (N_even r : ℤ), q.2 + b * (N_even r : ℤ)) }

/-- A permutation `w : Equiv.Perm (Fin (2r^2 - 1))` is torus-separated iff distinct points of
`torusCentersEven r w` lie at `L₁` distance at least `2r`. -/
def IsTorusSeparatedEven (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) : Prop :=
  ∀ p ∈ torusCentersEven r w, ∀ q ∈ torusCentersEven r w, p ≠ q →
    (d_even r : ℤ) ≤ taxicabDist p q

theorem zero_mem_torusCentersEven (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) :
    (0, 0) ∈ torusCentersEven r w :=
  ⟨(0, 0), Set.mem_insert _ _, 0, 0, by simp⟩

theorem plotPoint_mem_torusCentersEven (r : ℕ) (w : Equiv.Perm (Fin (n_even r)))
    (i : Fin (n_even r)) : plotPoint w i ∈ torusCentersEven r w :=
  ⟨plotPoint w i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, 0, 0, by simp⟩

theorem torusCentersEven_add_torus {r : ℕ} {w : Equiv.Perm (Fin (n_even r))} {c : ℤ × ℤ}
    (hc : c ∈ torusCentersEven r w) (a b : ℤ) :
    (c.1 + a * (N_even r : ℤ), c.2 + b * (N_even r : ℤ)) ∈ torusCentersEven r w := by
  obtain ⟨q, hq, a0, b0, rfl⟩ := hc
  exact ⟨q, hq, a0 + a, b0 + b, by ext <;> dsimp only <;> ring⟩

theorem IsTorusSeparatedEven.isValidEven {r : ℕ} {w : Equiv.Perm (Fin (n_even r))}
    (hw : IsTorusSeparatedEven r w) : IsValidEven r w := by
  intro i j hij
  apply hw _ (plotPoint_mem_torusCentersEven r w i) _ (plotPoint_mem_torusCentersEven r w j)
  intro heq
  exact hij (plotPoint_injective w heq)

theorem torusCentersEven_col_unique {r : ℕ} (hr : 1 ≤ r) {w : Equiv.Perm (Fin (n_even r))}
    {p q : ℤ × ℤ} (hp : p ∈ torusCentersEven r w) (hq : q ∈ torusCentersEven r w)
    (hx : (N_even r : ℤ) ∣ (p.1 - q.1)) : (N_even r : ℤ) ∣ (p.2 - q.2) := by
  have hN1 : (N_even r : ℤ) = (n_even r : ℤ) + 1 := by exact_mod_cast (n_even_add_one hr).symm
  obtain ⟨p₀, hp₀, a₁, b₁, rfl⟩ := hp
  obtain ⟨q₀, hq₀, a₂, b₂, rfl⟩ := hq
  have hp₀_b : 0 ≤ p₀.1 ∧ p₀.1 < (N_even r : ℤ) := by
    rcases Set.mem_insert_iff.mp hp₀ with rfl | ⟨i, rfl⟩
    · exact ⟨le_refl 0, by dsimp only; exact_mod_cast N_even_pos hr⟩
    · have hb := plotPoint_mem_box w i; omega
  have hq₀_b : 0 ≤ q₀.1 ∧ q₀.1 < (N_even r : ℤ) := by
    rcases Set.mem_insert_iff.mp hq₀ with rfl | ⟨j, rfl⟩
    · exact ⟨le_refl 0, by dsimp only; exact_mod_cast N_even_pos hr⟩
    · have hb := plotPoint_mem_box w j; omega
  have hdvd0 : (N_even r : ℤ) ∣ (p₀.1 - q₀.1) := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k - (a₁ - a₂), ?_⟩
    dsimp only at hk
    linarith
  obtain ⟨k, hk⟩ := hdvd0
  have hk0 : k = 0 := by nlinarith
  have hx0 : p₀.1 = q₀.1 := by nlinarith
  have hpq0 : p₀ = q₀ := by
    rcases Set.mem_insert_iff.mp hp₀ with rfl | ⟨i, rfl⟩ <;>
    rcases Set.mem_insert_iff.mp hq₀ with rfl | ⟨j, rfl⟩
    · rfl
    · exfalso; unfold plotPoint at hx0; dsimp only at hx0; omega
    · exfalso; unfold plotPoint at hx0; dsimp only at hx0; omega
    · have hij : i = j := Fin.ext (by unfold plotPoint at hx0; dsimp only at hx0; omega)
      rw [hij]
  rw [hpq0]
  refine ⟨b₁ - b₂, ?_⟩
  dsimp only
  ring

theorem torusCentersEven_permReverse {r : ℕ} (hr : 1 ≤ r) (w : Equiv.Perm (Fin (n_even r)))
    (c : ℤ × ℤ) :
    c ∈ torusCentersEven r (permReverse w) ↔ (-c.1, c.2) ∈ torusCentersEven r w := by
  have hN : ((n_even r : ℤ) + 1) = (N_even r : ℤ) := by exact_mod_cast n_even_add_one hr
  constructor
  · rintro ⟨q, hq, a, b, rfl⟩
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨i, rfl⟩
    · exact ⟨(0, 0), Set.mem_insert _ _, -a, b,
        Prod.ext (by dsimp only; ring) rfl⟩
    · refine ⟨plotPoint w (Fin.rev i), Set.mem_insert_of_mem _ ⟨Fin.rev i, rfl⟩, -a - 1, b, ?_⟩
      have hpr : plotPoint (permReverse w) i = ptFlipX (N_even r : ℤ) (plotPoint w (Fin.rev i)) := by
        rw [← hN]
        simpa [Fin.rev_rev] using plotPoint_permReverse w (Fin.rev i)
      rw [hpr]
      unfold ptFlipX
      exact Prod.ext (by dsimp only; ring) rfl
  · rintro ⟨q, hq, a, b, hceq⟩
    have hc1 : c.1 = -(q.1 + a * (N_even r : ℤ)) := by
      have := congrArg Prod.fst hceq; dsimp only at this; linarith
    have hc2 : c.2 = q.2 + b * (N_even r : ℤ) := congrArg Prod.snd hceq
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨i, rfl⟩
    · exact ⟨(0, 0), Set.mem_insert _ _, -a, b, Prod.ext (by dsimp only at hc1 ⊢; linarith) hc2⟩
    · refine ⟨plotPoint (permReverse w) (Fin.rev i),
        Set.mem_insert_of_mem _ ⟨Fin.rev i, rfl⟩, -a - 1, b, ?_⟩
      have hpr : plotPoint (permReverse w) (Fin.rev i) = ptFlipX (N_even r : ℤ) (plotPoint w i) := by
        rw [← hN]; exact plotPoint_permReverse w i
      rw [hpr]
      unfold ptFlipX
      exact Prod.ext (by dsimp only at hc1 ⊢; linarith) hc2

theorem isTorusSeparatedEven_permReverse {r : ℕ} (hr : 1 ≤ r) (w : Equiv.Perm (Fin (n_even r))) :
    IsTorusSeparatedEven r (permReverse w) ↔ IsTorusSeparatedEven r w := by
  have hdist : ∀ p q : ℤ × ℤ, taxicabDist (-p.1, p.2) (-q.1, q.2) = taxicabDist p q := by
    intro p q
    unfold taxicabDist
    dsimp only
    have h1 : |-p.1 - -q.1| = |p.1 - q.1| := by
      have heq : -p.1 - -q.1 = -(p.1 - q.1) := by ring
      rw [heq, abs_neg]
    rw [h1]
  constructor
  · intro hw p hp q hq hpq
    have hp' : (-p.1, p.2) ∈ torusCentersEven r (permReverse w) := by
      rw [torusCentersEven_permReverse hr w]; simpa using hp
    have hq' : (-q.1, q.2) ∈ torusCentersEven r (permReverse w) := by
      rw [torusCentersEven_permReverse hr w]; simpa using hq
    have hne' : (-p.1, p.2) ≠ (-q.1, q.2) := by
      intro h
      exact hpq (Prod.ext (by have := congrArg Prod.fst h; dsimp only at this; omega)
        (by have := congrArg Prod.snd h; exact this))
    rw [← hdist p q]
    exact hw _ hp' _ hq' hne'
  · intro hw p hp q hq hpq
    rw [torusCentersEven_permReverse hr w] at hp hq
    have hne' : (-p.1, p.2) ≠ (-q.1, q.2) := by
      intro h
      exact hpq (Prod.ext (by have := congrArg Prod.fst h; dsimp only at this; omega)
        (by have := congrArg Prod.snd h; exact this))
    rw [← hdist p q]
    exact hw _ hp _ hq hne'

/-- Rotated coordinates `(u, v) = (x + y, x - y)`. -/
def rotPt (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)

theorem rotPt_injective : Function.Injective rotPt := by
  intro p q h
  have h1 : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst h
  have h2 : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

theorem taxicabDist_eq_max_rotPt (p q : ℤ × ℤ) :
    taxicabDist p q = max |(rotPt p).1 - (rotPt q).1| |(rotPt p).2 - (rotPt q).2| := by
  unfold taxicabDist rotPt
  dsimp only
  have hsum : p.1 + p.2 - (q.1 + q.2) = (p.1 - q.1) + (p.2 - q.2) := by ring
  have hdiff : p.1 - p.2 - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) := by ring
  rw [hsum, hdiff]
  set a : ℤ := p.1 - q.1
  set b : ℤ := p.2 - q.2
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by omega : 0 ≤ a + b),
      max_eq_left (abs_le.mpr ⟨by omega, by omega⟩)]
  · rw [abs_of_nonneg ha, abs_of_neg hb, abs_of_nonneg (by omega : 0 ≤ a - b),
      max_eq_right (abs_le.mpr ⟨by omega, by omega⟩)]
    ring
  · rw [abs_of_neg ha, abs_of_nonneg hb, abs_of_neg (by omega : a - b < 0),
      max_eq_right (abs_le.mpr ⟨by omega, by omega⟩)]
    ring
  · rw [abs_of_neg ha, abs_of_neg hb, abs_of_neg (by omega : a + b < 0),
      max_eq_left (abs_le.mpr ⟨by omega, by omega⟩)]
    ring

/-- Image of `torusCentersEven r w` under `rotPt`. -/
def rotSet (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) : Set (ℤ × ℤ) :=
  rotPt '' torusCentersEven r w

theorem rotSet_add_period {r : ℕ} {w : Equiv.Perm (Fin (n_even r))} {s : ℤ × ℤ}
    (hs : s ∈ rotSet r w) (a b : ℤ) :
    (s.1 + a * ((2 * N_even r : ℕ) : ℤ), s.2 + b * ((2 * N_even r : ℕ) : ℤ)) ∈ rotSet r w := by
  obtain ⟨p, hp, rfl⟩ := hs
  refine ⟨(p.1 + (a + b) * (N_even r : ℤ), p.2 + (a - b) * (N_even r : ℤ)),
    torusCentersEven_add_torus hp (a + b) (a - b), ?_⟩
  unfold rotPt
  ext <;> push_cast <;> ring

/-- **Rotated Square Tiling:** For any torus-separated permutation `w : Equiv.Perm (Fin (2r^2 - 1))`,
the `2r × 2r` half-open integer squares anchored at `rotSet r w` tile `ℤ × ℤ` exactly. -/
theorem rotSet_isSquareTiling {r : ℕ} (hr : 2 ≤ r) {w : Equiv.Perm (Fin (n_even r))}
    (hw : IsTorusSeparatedEven r w) :
    IsSquareTiling (2 * (r : ℤ)) (rotSet r w) := by
  have hr1 : 1 ≤ r := by omega
  have hNpos : 0 < N_even r := N_even_pos hr1
  have hMpos : 0 < 2 * N_even r := by omega
  have hdisj : ∀ s₁ ∈ rotSet r w, ∀ s₂ ∈ rotSet r w, s₁ ≠ s₂ →
      Disjoint (intSquare (2 * (r : ℤ)) s₁) (intSquare (2 * (r : ℤ)) s₂) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have hd : (d_even r : ℤ) ≤ taxicabDist p q := hw p hp q hq hpq
    rw [taxicabDist_eq_max_rotPt] at hd
    unfold d_even at hd
    rcases hz1 with ⟨h1, h2, h3, h4⟩
    rcases hz2 with ⟨h5, h6, h7, h8⟩
    have hmax : max |(rotPt p).1 - (rotPt q).1| |(rotPt p).2 - (rotPt q).2| < 2 * (r : ℤ) := by
      refine max_lt (abs_lt.mpr ⟨by omega, by omega⟩) (abs_lt.mpr ⟨by omega, by omega⟩)
    push_cast at hd
    omega
  refine ⟨hdisj, ?_⟩
  -- Finite pigeonhole on `Fin (2 * N_even r) × Fin (2 * N_even r)` of size `(4 r^2)^2`.
  let M : ℕ := 2 * N_even r
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  let qPt : Option (Fin (n_even r)) → ℤ × ℤ
    | none => (0, 0)
    | some i => plotPoint w i
  let repPt : Option (Fin (n_even r)) × Bool → ℤ × ℤ := fun ob =>
    if ob.2 then ((rotPt (qPt ob.1)).1 + (N_even r : ℤ), (rotPt (qPt ob.1)).2 + (N_even r : ℤ))
    else rotPt (qPt ob.1)
  have hrep_mem : ∀ ob, repPt ob ∈ rotSet r w := by
    rintro ⟨o, b⟩
    have hq_mem : qPt o ∈ torusCentersEven r w := by
      cases o with
      | none => exact zero_mem_torusCentersEven r w
      | some i => exact plotPoint_mem_torusCentersEven r w i
    cases b
    · exact ⟨qPt o, hq_mem, rfl⟩
    · refine ⟨((qPt o).1 + 1 * (N_even r : ℤ), (qPt o).2 + 0 * (N_even r : ℤ)),
        torusCentersEven_add_torus hq_mem 1 0, ?_⟩
      simp only [repPt, rotPt, ↓reduceIte]
      exact Prod.ext (by ring) (by ring)
  let modM : ℤ × ℤ → Fin M × Fin M := fun z =>
    (⟨(z.1 % (M : ℤ)).toNat, by
        have h1 := Int.emod_nonneg z.1 hMZ.ne'
        have h2 := Int.emod_lt_of_pos z.1 hMZ
        omega⟩,
     ⟨(z.2 % (M : ℤ)).toNat, by
        have h1 := Int.emod_nonneg z.2 hMZ.ne'
        have h2 := Int.emod_lt_of_pos z.2 hMZ
        omega⟩)
  let tileMap : (Option (Fin (n_even r)) × Bool) × (Fin (2 * r) × Fin (2 * r)) → Fin M × Fin M :=
    fun x => modM ((repPt x.1).1 + (x.2.1.val : ℤ), (repPt x.1).2 + (x.2.2.val : ℤ))
  have hinj : Function.Injective tileMap := by
    rintro ⟨⟨o₁, b₁⟩, ⟨dx₁, dy₁⟩⟩ ⟨⟨o₂, b₂⟩, ⟨dx₂, dy₂⟩⟩ heq
    have hxmod : ((repPt (o₁, b₁)).1 + (dx₁.val : ℤ)) % (M : ℤ) =
        ((repPt (o₂, b₂)).1 + (dx₂.val : ℤ)) % (M : ℤ) := by
      have h1 := congrArg (fun p : Fin M × Fin M => p.1.val) heq
      dsimp only [tileMap, modM] at h1
      have ha1 := Int.emod_nonneg ((repPt (o₁, b₁)).1 + (dx₁.val : ℤ)) hMZ.ne'
      have ha2 := Int.emod_nonneg ((repPt (o₂, b₂)).1 + (dx₂.val : ℤ)) hMZ.ne'
      omega
    have hymod : ((repPt (o₁, b₁)).2 + (dy₁.val : ℤ)) % (M : ℤ) =
        ((repPt (o₂, b₂)).2 + (dy₂.val : ℤ)) % (M : ℤ) := by
      have h2 := congrArg (fun p : Fin M × Fin M => p.2.val) heq
      dsimp only [tileMap, modM] at h2
      have ha1 := Int.emod_nonneg ((repPt (o₁, b₁)).2 + (dy₁.val : ℤ)) hMZ.ne'
      have ha2 := Int.emod_nonneg ((repPt (o₂, b₂)).2 + (dy₂.val : ℤ)) hMZ.ne'
      omega
    obtain ⟨a, ha⟩ := Int.ModEq.dvd hxmod
    obtain ⟨b, hb⟩ := Int.ModEq.dvd hymod
    let s₁' : ℤ × ℤ := ((repPt (o₁, b₁)).1 + a * (M : ℤ), (repPt (o₁, b₁)).2 + b * (M : ℤ))
    have hs₁'_mem : s₁' ∈ rotSet r w := rotSet_add_period (hrep_mem (o₁, b₁)) a b
    have hs₂_mem : repPt (o₂, b₂) ∈ rotSet r w := hrep_mem (o₂, b₂)
    let z₂ : ℤ × ℤ := ((repPt (o₂, b₂)).1 + (dx₂.val : ℤ), (repPt (o₂, b₂)).2 + (dy₂.val : ℤ))
    have hz₂_in_1 : z₂ ∈ intSquare (2 * (r : ℤ)) s₁' := by
      have hdx1 : (dx₁.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dx₁.isLt
      have hdy1 : (dy₁.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dy₁.isLt
      have hdx1_nn : (0 : ℤ) ≤ (dx₁.val : ℤ) := Nat.cast_nonneg _
      have hdy1_nn : (0 : ℤ) ≤ (dy₁.val : ℤ) := Nat.cast_nonneg _
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [z₂, s₁'] <;> linarith only [ha, hb, hdx1, hdy1, hdx1_nn, hdy1_nn]
    have hz₂_in_2 : z₂ ∈ intSquare (2 * (r : ℤ)) (repPt (o₂, b₂)) := by
      have hdx2 : (dx₂.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dx₂.isLt
      have hdy2 : (dy₂.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dy₂.isLt
      have hdx2_nn : (0 : ℤ) ≤ (dx₂.val : ℤ) := Nat.cast_nonneg _
      have hdy2_nn : (0 : ℤ) ≤ (dy₂.val : ℤ) := Nat.cast_nonneg _
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [z₂] <;> linarith only [hdx2, hdy2, hdx2_nn, hdy2_nn]
    have hs_eq : s₁' = repPt (o₂, b₂) := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj s₁' hs₁'_mem (repPt (o₂, b₂)) hs₂_mem hne) hz₂_in_1 hz₂_in_2
    have hs_x : (repPt (o₁, b₁)).1 + a * (M : ℤ) = (repPt (o₂, b₂)).1 := congrArg Prod.fst hs_eq
    have hs_y : (repPt (o₁, b₁)).2 + b * (M : ℤ) = (repPt (o₂, b₂)).2 := congrArg Prod.snd hs_eq
    have hdx_eq : dx₁ = dx₂ := Fin.ext (by
      have : (dx₁.val : ℤ) = (dx₂.val : ℤ) := by linarith only [ha, hs_x]
      exact_mod_cast this)
    have hdy_eq : dy₁ = dy₂ := Fin.ext (by
      have : (dy₁.val : ℤ) = (dy₂.val : ℤ) := by linarith only [hb, hs_y]
      exact_mod_cast this)
    -- Now `repPt (o₂, b₂) - repPt (o₁, b₁) = (a * 2N, b * 2N)` forces `o₁ = o₂` and `b₁ = b₂`.
    have hM_eq : (M : ℤ) = 2 * (N_even r : ℤ) := by dsimp only [M]; push_cast; ring
    have h1 : (repPt (o₂, b₂)).1 - (repPt (o₁, b₁)).1 = a * (2 * (N_even r : ℤ)) := by
      rw [hM_eq] at hs_x; linarith only [hs_x]
    have h2 : (repPt (o₂, b₂)).2 - (repPt (o₁, b₁)).2 = b * (2 * (N_even r : ℤ)) := by
      rw [hM_eq] at hs_y; linarith only [hs_y]
    let c₁ : ℤ := if b₁ then 1 else 0
    let c₂ : ℤ := if b₂ then 1 else 0
    have hr1_eq : (repPt (o₁, b₁)).1 = (qPt o₁).1 + (qPt o₁).2 + c₁ * (N_even r : ℤ) ∧
        (repPt (o₁, b₁)).2 = (qPt o₁).1 - (qPt o₁).2 + c₁ * (N_even r : ℤ) := by
      cases b₁ <;> simp [repPt, rotPt, c₁]
    have hr2_eq : (repPt (o₂, b₂)).1 = (qPt o₂).1 + (qPt o₂).2 + c₂ * (N_even r : ℤ) ∧
        (repPt (o₂, b₂)).2 = (qPt o₂).1 - (qPt o₂).2 + c₂ * (N_even r : ℤ) := by
      cases b₂ <;> simp [repPt, rotPt, c₂]
    have hq_diff : (qPt o₂).1 - (qPt o₁).1 = (a + b - (c₂ - c₁)) * (N_even r : ℤ) := by
      linarith only [hr1_eq.1, hr1_eq.2, hr2_eq.1, hr2_eq.2, h1, h2]
    have hNZ : (0 : ℤ) < (N_even r : ℤ) := by exact_mod_cast hNpos
    have hq1_b : 0 ≤ (qPt o₁).1 ∧ (qPt o₁).1 < (N_even r : ℤ) := by
      have hN1 : (N_even r : ℤ) = (n_even r : ℤ) + 1 := by exact_mod_cast (n_even_add_one hr1).symm
      cases o₁ with
      | none => exact ⟨le_refl 0, by dsimp only [qPt]; exact hNZ⟩
      | some i => have hb := plotPoint_mem_box w i; dsimp only [qPt]; omega
    have hq2_b : 0 ≤ (qPt o₂).1 ∧ (qPt o₂).1 < (N_even r : ℤ) := by
      have hN1 : (N_even r : ℤ) = (n_even r : ℤ) + 1 := by exact_mod_cast (n_even_add_one hr1).symm
      cases o₂ with
      | none => exact ⟨le_refl 0, by dsimp only [qPt]; exact hNZ⟩
      | some i => have hb := plotPoint_mem_box w i; dsimp only [qPt]; omega
    have hmul0 : a + b - (c₂ - c₁) = 0 := by
      nlinarith only [hq_diff, hq1_b.1, hq1_b.2, hq2_b.1, hq2_b.2, hNZ]
    have hq1_eq : (qPt o₁).1 = (qPt o₂).1 := by
      rw [hmul0, zero_mul] at hq_diff; linarith only [hq_diff]
    have ho_eq : o₁ = o₂ := by
      cases o₁ <;> cases o₂
      · rfl
      · exfalso; dsimp only [qPt, plotPoint] at hq1_eq; omega
      · exfalso; dsimp only [qPt, plotPoint] at hq1_eq; omega
      · dsimp only [qPt, plotPoint] at hq1_eq
        exact congrArg some (Fin.ext (by omega))
    have hr1_eq' : (repPt (o₁, b₁)).1 = (qPt o₂).1 + (qPt o₂).2 + c₁ * (N_even r : ℤ) := by
      rw [← ho_eq]; exact hr1_eq.1
    have hc_eq : (c₂ - c₁) * (N_even r : ℤ) = a * (2 * (N_even r : ℤ)) := by
      linarith only [hr1_eq', hr2_eq.1, h1]
    have hc_div : c₂ - c₁ = 2 * a := by nlinarith only [hc_eq, hNZ]
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp [c₁, c₂] at hc_div <;> first | rfl | omega
    exact Prod.ext (Prod.ext ho_eq hb_eq) (Prod.ext hdx_eq hdy_eq)
  have hbij : Function.Bijective tileMap :=
    (Fintype.bijective_iff_injective_and_card tileMap).mpr ⟨hinj, by
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
      have hN1 : n_even r + 1 = N_even r := n_even_add_one hr1
      rw [hN1]
      dsimp only [M]
      unfold N_even
      ring⟩
  intro z
  obtain ⟨⟨ob, ⟨dx, dy⟩⟩, hmap⟩ := hbij.2 (modM z)
  have hxmod : ((repPt ob).1 + (dx.val : ℤ)) % (M : ℤ) = z.1 % (M : ℤ) := by
    have h1 := congrArg (fun p : Fin M × Fin M => p.1.val) hmap
    dsimp only [tileMap, modM] at h1
    have ha1 := Int.emod_nonneg ((repPt ob).1 + (dx.val : ℤ)) hMZ.ne'
    have ha2 := Int.emod_nonneg z.1 hMZ.ne'
    omega
  have hymod : ((repPt ob).2 + (dy.val : ℤ)) % (M : ℤ) = z.2 % (M : ℤ) := by
    have h2 := congrArg (fun p : Fin M × Fin M => p.2.val) hmap
    dsimp only [tileMap, modM] at h2
    have ha1 := Int.emod_nonneg ((repPt ob).2 + (dy.val : ℤ)) hMZ.ne'
    have ha2 := Int.emod_nonneg z.2 hMZ.ne'
    omega
  obtain ⟨a, ha⟩ := Int.ModEq.dvd hxmod
  obtain ⟨b, hb⟩ := Int.ModEq.dvd hymod
  refine ⟨((repPt ob).1 + a * (M : ℤ), (repPt ob).2 + b * (M : ℤ)),
    rotSet_add_period (hrep_mem ob) a b, ?_⟩
  have hdx : (dx.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dx.isLt
  have hdy : (dy.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast dy.isLt
  have hdx_nn : (0 : ℤ) ≤ (dx.val : ℤ) := Nat.cast_nonneg _
  have hdy_nn : (0 : ℤ) ≤ (dy.val : ℤ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith only [ha, hb, hdx, hdy, hdx_nn, hdy_nn]

/-! ## Section 3: From Horizontal Periodicity to Sheared Strips and Full Classification -/

/-- Valid `r`-periodic strip shift sequence predicate matching the paper's `T(λ)` definition. -/
def IsEvenStripShift (r : ℕ) (lam : ℤ → ℤ) : Prop :=
  lam 0 = 0 ∧
  (∀ i : ℤ, lam (i + (r : ℤ)) = lam i) ∧
  (∀ i : ℤ, 0 ≤ lam i ∧ lam i < (r : ℤ)) ∧
  (∀ i j : ℤ, 0 ≤ i → i < (r : ℤ) → 0 ≤ j → j < (r : ℤ) → lam i = lam j → i = j)

/-- A permutation `w : Equiv.Perm (Fin (2r^2 - 1))` is a positive sheared strip permutation. -/
def IsEvenStripPerm (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) : Prop :=
  ∃ lam : ℤ → ℤ, IsEvenStripShift r lam ∧
    ∀ i : Fin (n_even r), plotPoint w i ∈ stripSet r lam

/-- A permutation `w : Equiv.Perm (Fin (2r^2 - 1))` is a mirror sheared strip permutation. -/
def IsEvenStripPermMirror (r : ℕ) (w : Equiv.Perm (Fin (n_even r))) : Prop :=
  IsEvenStripPerm r (permReverse w)

/-- Every valid strip shift sequence `lam` equals `stripLam r π` for a unique
`π : Equiv.Perm (Fin (r - 1))`. -/
theorem exists_perm_of_isEvenStripShift {r : ℕ} (hr : 2 ≤ r) {lam : ℤ → ℤ}
    (hlam : IsEvenStripShift r lam) :
    ∃ π : Equiv.Perm (Fin (r - 1)), ∀ i : ℤ, stripLam r π i = lam i := by
  rcases hlam with ⟨h0, hper, hbnd, hinj⟩
  have hper_mul : ∀ i k : ℤ, lam (i + k * (r : ℤ)) = lam i := by
    intro i k
    refine Int.induction_on k ?_ ?_ ?_
    · simp
    · intro n ih
      have heq : i + ((n : ℤ) + 1) * (r : ℤ) = (i + (n : ℤ) * (r : ℤ)) + (r : ℤ) := by ring
      rw [heq, hper, ih]
    · intro n ih
      have heq : (i + (-(n : ℤ) - 1) * (r : ℤ)) + (r : ℤ) = i + (-(n : ℤ)) * (r : ℤ) := by ring
      rw [← hper (i + (-(n : ℤ) - 1) * (r : ℤ)), heq, ih]
  have hpos : ∀ j : Fin (r - 1), 1 ≤ lam ((j.val : ℤ) + 1) := by
    intro j
    have hj := j.isLt
    have hb := hbnd ((j.val : ℤ) + 1)
    by_contra hlt
    have hze : lam ((j.val : ℤ) + 1) = 0 := by omega
    have heq := hinj ((j.val : ℤ) + 1) 0 (by omega) (by omega) (le_refl 0) (by omega) (hze.trans h0.symm)
    omega
  let f : Fin (r - 1) → Fin (r - 1) := fun j =>
    ⟨(lam ((j.val : ℤ) + 1)).toNat - 1, by
      have hj := j.isLt
      have hp := hpos j
      have hb := hbnd ((j.val : ℤ) + 1)
      omega⟩
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    dsimp only [f] at hv
    have hp1 := hpos j₁
    have hp2 := hpos j₂
    have hlam_eq : lam ((j₁.val : ℤ) + 1) = lam ((j₂.val : ℤ) + 1) := by omega
    have hj1 := j₁.isLt
    have hj2 := j₂.isLt
    have hval := hinj _ _ (by omega) (by omega) (by omega) (by omega) hlam_eq
    exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (r - 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨π, fun i => ?_⟩
  have hrpos : (0 : ℤ) < (r : ℤ) := by omega
  let i0 : ℤ := i % (r : ℤ)
  have hi0_nn : 0 ≤ i0 := Int.emod_nonneg i hrpos.ne'
  have hi0_lt : i0 < (r : ℤ) := Int.emod_lt_of_pos i hrpos
  have hdiv : i0 + (i / (r : ℤ)) * (r : ℤ) = i := by
    have := Int.emod_add_mul_ediv i (r : ℤ); linarith
  have hlam_i : lam i = lam i0 := by
    rw [← hdiv, hper_mul]
  let iFin : Fin r := ⟨i0.toNat, by omega⟩
  have hstrip_i : stripLam r π i = (laNat r π iFin : ℤ) := by
    unfold stripLam
    simp only [show 1 ≤ r by omega, ↓reduceDIte]
    rfl
  rw [hstrip_i, hlam_i]
  unfold laNat
  by_cases hz : iFin.val = 0
  · simp only [hz, ↓reduceDIte]
    have hi0z : i0 = 0 := by dsimp only [iFin] at hz; omega
    rw [hi0z, h0]
    rfl
  · simp only [hz, ↓reduceDIte]
    have hpos_iFin : 1 ≤ iFin.val := Nat.pos_of_ne_zero hz
    have hπval : (π ⟨iFin.val - 1, by omega⟩).val = (f ⟨iFin.val - 1, by omega⟩).val := rfl
    rw [hπval]
    dsimp only [f]
    have hp := hpos ⟨iFin.val - 1, by omega⟩
    have hiFin_eq : (iFin.val : ℤ) = i0 := by dsimp only [iFin]; omega
    have hi0_eq : ((iFin.val - 1 : ℕ) : ℤ) + 1 = i0 := by omega
    rw [hi0_eq] at hp ⊢
    omega

theorem stripLam_isEvenStripShift {r : ℕ} (hr : 2 ≤ r) (π : Equiv.Perm (Fin (r - 1))) :
    IsEvenStripShift r (stripLam r π) := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨stripLam_zero hr1 π, stripLam_add_r hr1 π, stripLam_bounds hr1 π, ?_⟩
  intro i j hi1 hi2 hj1 hj2 heq
  let iF : Fin r := ⟨i.toNat, by omega⟩
  let jF : Fin r := ⟨j.toNat, by omega⟩
  have hiF : (iF.val : ℤ) = i := by dsimp only [iF]; omega
  have hjF : (jF.val : ℤ) = j := by dsimp only [jF]; omega
  rw [← hiF, ← hjF, stripLam_fin hr1 π iF, stripLam_fin hr1 π jF] at heq
  have hnat : laNat r π iF = laNat r π jF := by exact_mod_cast heq
  have hFin := laNat_injective π hnat
  have hval := congrArg Fin.val hFin
  omega

theorem isEvenStripPerm_iff_exists_stripPerm {r : ℕ} (hr : 2 ≤ r)
    (w : Equiv.Perm (Fin (n_even r))) :
    IsEvenStripPerm r w ↔ ∃ π : Equiv.Perm (Fin (r - 1)), w = stripPerm r hr π := by
  have hr1 : 1 ≤ r := by omega
  have hN1 : (N_even r : ℤ) = (n_even r : ℤ) + 1 := by exact_mod_cast (n_even_add_one hr1).symm
  constructor
  · rintro ⟨lam, hlam, hplot⟩
    obtain ⟨π, hπ⟩ := exists_perm_of_isEvenStripShift hr hlam
    refine ⟨π, ?_⟩
    ext x
    have hmem : plotPoint w x ∈ stripSet r (stripLam r π) := by
      have hx := hplot x
      obtain ⟨i, j, hij⟩ := hx
      exact ⟨i, j, by rw [hij]; unfold stripPt; rw [hπ i]⟩
    rw [mem_stripSet_iff_torus_of_stripPerm r hr π] at hmem
    obtain ⟨q, hq, hdx, hdy⟩ := hmem
    have hpx := plotPoint_mem_box w x
    have hqx : 0 ≤ q.1 ∧ q.1 < (N_even r : ℤ) := by
      rcases Set.mem_insert_iff.mp hq with rfl | ⟨y, rfl⟩
      · exact ⟨le_refl 0, by dsimp only; exact_mod_cast N_even_pos hr1⟩
      · have hb := plotPoint_mem_box (stripPerm r hr π) y; omega
    obtain ⟨kx, hkx⟩ := hdx
    have hkx0 : kx = 0 := by nlinarith
    have hx_eq : (plotPoint w x).1 = q.1 := by nlinarith
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨y, rfl⟩
    · exfalso; unfold plotPoint at hx_eq; dsimp only at hx_eq; omega
    · have hxy : x = y := Fin.ext (by unfold plotPoint at hx_eq; dsimp only at hx_eq; omega)
      subst hxy
      have hpy := plotPoint_mem_box (stripPerm r hr π) x
      obtain ⟨ky, hky⟩ := hdy
      have hky0 : ky = 0 := by nlinarith
      have hy_eq : (plotPoint w x).2 = (plotPoint (stripPerm r hr π) x).2 := by nlinarith
      unfold plotPoint at hy_eq
      dsimp only at hy_eq
      omega
  · rintro ⟨π, rfl⟩
    exact ⟨stripLam r π, stripLam_isEvenStripShift hr π,
      fun i => plotPoint_stripPerm_mem_stripSet r hr π i⟩

theorem isEvenStripPermMirror_iff_exists_stripPermMirror {r : ℕ} (hr : 2 ≤ r)
    (w : Equiv.Perm (Fin (n_even r))) :
    IsEvenStripPermMirror r w ↔ ∃ π : Equiv.Perm (Fin (r - 1)), w = stripPermMirror r hr π := by
  unfold IsEvenStripPermMirror stripPermMirror
  rw [isEvenStripPerm_iff_exists_stripPerm hr (permReverse w)]
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    rw [← hπ]
    ext i
    simp [permReverse]
  · rintro ⟨π, rfl⟩
    refine ⟨π, ?_⟩
    ext i
    simp [permReverse]

theorem torusCentersEven_stripPerm (r : ℕ) (hr : 2 ≤ r) (π : Equiv.Perm (Fin (r - 1))) :
    torusCentersEven r (stripPerm r hr π) = stripSet r (stripLam r π) := by
  ext p
  rw [mem_stripSet_iff_torus_of_stripPerm r hr π]
  constructor
  · rintro ⟨q, hq, a, b, rfl⟩
    exact ⟨q, hq, ⟨a, by dsimp only; ring⟩, ⟨b, by dsimp only; ring⟩⟩
  · rintro ⟨q, hq, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨q, hq, a, b, Prod.ext (by linarith) (by linarith)⟩

theorem stripPerm_isTorusSeparatedEven (r : ℕ) (hr : 2 ≤ r) (π : Equiv.Perm (Fin (r - 1))) :
    IsTorusSeparatedEven r (stripPerm r hr π) := by
  intro p hp q hq hpq
  rw [torusCentersEven_stripPerm r hr π] at hp hq
  exact stripSet_dist (by omega) (stripLam r π) hp hq hpq

theorem stripPermMirror_isTorusSeparatedEven (r : ℕ) (hr : 2 ≤ r) (π : Equiv.Perm (Fin (r - 1))) :
    IsTorusSeparatedEven r (stripPermMirror r hr π) :=
  (isTorusSeparatedEven_permReverse (by omega) (stripPerm r hr π)).mpr
    (stripPerm_isTorusSeparatedEven r hr π)

/-- Horizontal `2r`-periodicity of `rotSet r w` forces `w = stripPerm r hr π`. -/
private theorem even_torus_of_horiz_periodic {r : ℕ} (hr : 2 ≤ r)
    {w : Equiv.Perm (Fin (n_even r))} (hw : IsTorusSeparatedEven r w)
    (hH : ∀ s : ℤ × ℤ, s ∈ rotSet r w ↔ (s.1 + 2 * (r : ℤ), s.2) ∈ rotSet r w) :
    ∃ π : Equiv.Perm (Fin (r - 1)), w = stripPerm r hr π := by
  have hr1 : 1 ≤ r := by omega
  have hLpos : (0 : ℤ) < 2 * (r : ℤ) := by omega
  have hT := rotSet_isSquareTiling hr hw
  have hT' := hT.swap
  -- `0` is a full column of `S' = Prod.swap '' rotSet r w`.
  have hcol0 : IsFullCol (2 * (r : ℤ)) (Prod.swap '' rotSet r w) 0 := by
    have hzero : ((0 : ℤ), (0 : ℤ)) ∈ rotSet r w :=
      ⟨(0, 0), zero_mem_torusCentersEven r w, by simp [rotPt]⟩
    refine ⟨0, fun k => ?_⟩
    have hk : (0 + k * (2 * (r : ℤ)), (0 : ℤ)) ∈ rotSet r w := by
      refine Int.induction_on k ?_ ?_ ?_
      · simpa using hzero
      · intro n ih
        have heq : (0 : ℤ) + ((n : ℤ) + 1) * (2 * (r : ℤ)) =
            (0 + (n : ℤ) * (2 * (r : ℤ))) + 2 * (r : ℤ) := by ring
        rw [heq]
        exact (hH _).mp ih
      · intro n ih
        have heq : (0 + (-(n : ℤ) - 1) * (2 * (r : ℤ))) + 2 * (r : ℤ) =
            0 + (-(n : ℤ)) * (2 * (r : ℤ)) := by ring
        exact (hH _).mpr (by rwa [heq])
    exact ⟨(0 + k * (2 * (r : ℤ)), 0), hk, rfl⟩
  have hallcols : ∀ i : ℤ, IsFullCol (2 * (r : ℤ)) (Prod.swap '' rotSet r w) (i * (2 * (r : ℤ))) := by
    intro i
    simpa using hcol0.all_cols hLpos hT' i
  -- Normalize the horizontal offset `uShift i ∈ [0, 2r)` on each horizontal strip `v = 2ri`.
  let uRaw : ℤ → ℤ := fun i => Classical.choose (hallcols i)
  have huRaw : ∀ i k : ℤ, (uRaw i + k * (2 * (r : ℤ)), i * (2 * (r : ℤ))) ∈ rotSet r w := by
    intro i k
    have hmem := Classical.choose_spec (hallcols i) k
    obtain ⟨p, hp, hswap⟩ := hmem
    have hp1 : p.1 = uRaw i + k * (2 * (r : ℤ)) := congrArg Prod.snd hswap
    have hp2 : p.2 = i * (2 * (r : ℤ)) := congrArg Prod.fst hswap
    have hpeq : p = (uRaw i + k * (2 * (r : ℤ)), i * (2 * (r : ℤ))) := Prod.ext hp1 hp2
    rwa [← hpeq]
  let uShift : ℤ → ℤ := fun i => uRaw i % (2 * (r : ℤ))
  have huShift_b : ∀ i : ℤ, 0 ≤ uShift i ∧ uShift i < 2 * (r : ℤ) := fun i =>
    ⟨Int.emod_nonneg _ hLpos.ne', Int.emod_lt_of_pos _ hLpos⟩
  have huShift_mem : ∀ i j : ℤ, (uShift i + j * (2 * (r : ℤ)), i * (2 * (r : ℤ))) ∈ rotSet r w := by
    intro i j
    have hdiv : uShift i + (2 * (r : ℤ)) * (uRaw i / (2 * (r : ℤ))) = uRaw i :=
      Int.emod_add_mul_ediv (uRaw i) (2 * (r : ℤ))
    have heq : uShift i + j * (2 * (r : ℤ)) =
        uRaw i + (j - uRaw i / (2 * (r : ℤ))) * (2 * (r : ℤ)) := by linarith
    rw [heq]
    exact huRaw i (j - uRaw i / (2 * (r : ℤ)))
  have huShift_uniq : ∀ i u : ℤ, (u, i * (2 * (r : ℤ))) ∈ rotSet r w →
      (2 * (r : ℤ)) ∣ (u - uShift i) := by
    intro i u hu
    let j : ℤ := (u - uShift i) / (2 * (r : ℤ))
    have hmod_nn : 0 ≤ (u - uShift i) % (2 * (r : ℤ)) := Int.emod_nonneg _ hLpos.ne'
    have hmod_lt : (u - uShift i) % (2 * (r : ℤ)) < 2 * (r : ℤ) := Int.emod_lt_of_pos _ hLpos
    have hdiv : (u - uShift i) % (2 * (r : ℤ)) + (2 * (r : ℤ)) * j = u - uShift i :=
      Int.emod_add_mul_ediv _ _
    have hs1 : (uShift i + j * (2 * (r : ℤ)), i * (2 * (r : ℤ))) ∈ rotSet r w := huShift_mem i j
    have hz1 : (u, i * (2 * (r : ℤ))) ∈ intSquare (2 * (r : ℤ)) (u, i * (2 * (r : ℤ))) :=
      ⟨le_refl _, by omega, le_refl _, by omega⟩
    have hz2 : (u, i * (2 * (r : ℤ))) ∈
        intSquare (2 * (r : ℤ)) (uShift i + j * (2 * (r : ℤ)), i * (2 * (r : ℤ))) :=
      ⟨by linarith, by linarith, le_refl _, by omega⟩
    have heq := hT.eq_of_mem hu hs1 hz1 hz2
    have hx := congrArg Prod.fst heq
    dsimp only at hx
    exact ⟨j, by linarith⟩
  -- Every `uShift i` is even because `(uShift i, 2ri) = (x + y, x - y)`.
  have huShift_even : ∀ i : ℤ, 2 ∣ uShift i := by
    intro i
    have hmem : (uShift i, i * (2 * (r : ℤ))) ∈ rotSet r w := by
      simpa using huShift_mem i 0
    obtain ⟨p, _, hp⟩ := hmem
    have h1 : p.1 + p.2 = uShift i := congrArg Prod.fst hp
    have h2 : p.1 - p.2 = i * (2 * (r : ℤ)) := congrArg Prod.snd hp
    exact ⟨p.1 - i * (r : ℤ), by linarith⟩
  let lam : ℤ → ℤ := fun i => uShift i / 2
  have h2lam : ∀ i : ℤ, 2 * lam i = uShift i := by
    intro i
    obtain ⟨t, ht⟩ := huShift_even i
    dsimp only [lam]
    omega
  have hlam_b : ∀ i : ℤ, 0 ≤ lam i ∧ lam i < (r : ℤ) := by
    intro i
    have hb := huShift_b i
    have h2 := h2lam i
    omega
  -- Show `stripPt r lam i j ∈ torusCentersEven r w` for all `i, j`.
  have hstrip_mem : ∀ i j : ℤ, stripPt r lam i j ∈ torusCentersEven r w := by
    intro i j
    have hmem := huShift_mem i j
    obtain ⟨p, hp, hrot⟩ := hmem
    have hpt : rotPt (stripPt r lam i j) = (uShift i + j * (2 * (r : ℤ)), i * (2 * (r : ℤ))) := by
      unfold rotPt stripPt
      have h2 := h2lam i
      ext <;> dsimp only <;> linarith
    have heq : stripPt r lam i j = p := rotPt_injective (hpt.trans hrot.symm)
    rwa [heq]
  -- Verify `IsEvenStripShift r lam`.
  have hlam0 : lam 0 = 0 := by
    have hzero : ((0 : ℤ), (0 : ℤ) * (2 * (r : ℤ))) ∈ rotSet r w :=
      ⟨(0, 0), zero_mem_torusCentersEven r w, by simp [rotPt]⟩
    obtain ⟨k, hk⟩ := huShift_uniq 0 0 hzero
    have h2 := h2lam 0
    have hb := hlam_b 0
    have hlk : lam 0 = -(r : ℤ) * k := by linarith only [hk, h2]
    have hk0 : k = 0 := by nlinarith only [hlk, hb.1, hb.2, hr1]
    rw [hk0, mul_zero] at hlk
    exact hlk
  have hlam_per : ∀ i : ℤ, lam (i + (r : ℤ)) = lam i := by
    intro i
    have hp : stripPt r lam i 0 ∈ torusCentersEven r w := hstrip_mem i 0
    have hpN : ((stripPt r lam i 0).1 + 1 * (N_even r : ℤ),
        (stripPt r lam i 0).2 + 0 * (N_even r : ℤ)) ∈ torusCentersEven r w :=
      torusCentersEven_add_torus hp 1 0
    have hrotN : (2 * lam i + 2 * (r : ℤ) * (r : ℤ), (i + (r : ℤ)) * (2 * (r : ℤ))) ∈ rotSet r w := by
      refine ⟨_, hpN, ?_⟩
      unfold rotPt stripPt N_even
      ext <;> push_cast <;> ring
    obtain ⟨k, hk⟩ := huShift_uniq (i + (r : ℤ)) (2 * lam i + 2 * (r : ℤ) * (r : ℤ)) hrotN
    have h2 := h2lam (i + (r : ℤ))
    have hb1 := hlam_b i
    have hb2 := hlam_b (i + (r : ℤ))
    have hk_eq : lam i - lam (i + (r : ℤ)) = (k - (r : ℤ)) * (r : ℤ) := by linarith
    have hk0 : k - (r : ℤ) = 0 := by nlinarith
    nlinarith
  have hlam_inj : ∀ i₁ i₂ : ℤ, 0 ≤ i₁ → i₁ < (r : ℤ) → 0 ≤ i₂ → i₂ < (r : ℤ) →
      lam i₁ = lam i₂ → i₁ = i₂ := by
    intro i₁ i₂ hi1_0 hi1_r hi2_0 hi2_r heq
    have hp1 : stripPt r lam i₁ (-i₁) ∈ torusCentersEven r w := hstrip_mem i₁ (-i₁)
    have hp2 : stripPt r lam i₂ (-i₂) ∈ torusCentersEven r w := hstrip_mem i₂ (-i₂)
    have hx_eq : (stripPt r lam i₁ (-i₁)).1 - (stripPt r lam i₂ (-i₂)).1 = 0 := by
      unfold stripPt; dsimp only; linarith
    have hdy : (N_even r : ℤ) ∣
        ((stripPt r lam i₁ (-i₁)).2 - (stripPt r lam i₂ (-i₂)).2) :=
      torusCentersEven_col_unique hr1 hp1 hp2 (by rw [hx_eq]; exact dvd_zero _)
    have hy_val : (stripPt r lam i₁ (-i₁)).2 - (stripPt r lam i₂ (-i₂)).2 =
        2 * (r : ℤ) * (i₂ - i₁) := by
      unfold stripPt; dsimp only; linarith
    rw [hy_val] at hdy
    obtain ⟨k, hk⟩ := hdy
    have hN : (N_even r : ℤ) = 2 * (r : ℤ) * (r : ℤ) := by unfold N_even; push_cast; ring
    rw [hN] at hk
    have hdiff : i₂ - i₁ = (r : ℤ) * k := by nlinarith
    have hk0 : k = 0 := by nlinarith
    nlinarith
  have hshift : IsEvenStripShift r lam := ⟨hlam0, hlam_per, hlam_b, hlam_inj⟩
  -- Every plot point of `w` lies in `stripSet r lam`.
  have hplot : ∀ x : Fin (n_even r), plotPoint w x ∈ stripSet r lam := by
    intro x
    have hs : rotPt (plotPoint w x) ∈ rotSet r w :=
      ⟨plotPoint w x, plotPoint_mem_torusCentersEven r w x, rfl⟩
    have hs' : Prod.swap (rotPt (plotPoint w x)) ∈ Prod.swap '' rotSet r w := ⟨_, hs, rfl⟩
    obtain ⟨i, hi⟩ := hcol0.mem_col_exists hLpos hT' hs'
    have hv : (rotPt (plotPoint w x)).2 = i * (2 * (r : ℤ)) := by
      simpa using hi
    have hmem_v : ((rotPt (plotPoint w x)).1, i * (2 * (r : ℤ))) ∈ rotSet r w := by
      rwa [← hv]
    obtain ⟨j, hj⟩ := huShift_uniq i (rotPt (plotPoint w x)).1 hmem_v
    refine ⟨i, j, ?_⟩
    apply rotPt_injective
    have hpt : rotPt (stripPt r lam i j) = (uShift i + j * (2 * (r : ℤ)), i * (2 * (r : ℤ))) := by
      unfold rotPt stripPt
      have h2 := h2lam i
      ext <;> dsimp only <;> linarith
    rw [hpt]
    exact Prod.ext (by linarith) hv
  exact (isEvenStripPerm_iff_exists_stripPerm hr w).mp ⟨lam, hshift, hplot⟩

/-- **Proposition 4 (Explicit Permutation Form):**
For every `r ≥ 2` (even `k = 2r - 2`, minimal size `n = 2r^2 - 1`), a permutation
`w : Equiv.Perm (Fin (2r^2 - 1))` is torus-separated iff `w = stripPerm r hr π` or
`w = stripPermMirror r hr π` for some `π : Equiv.Perm (Fin (r - 1))`. -/
theorem even_torus_separated_iff_stripPerm (r : ℕ) (hr : 2 ≤ r)
    (w : Equiv.Perm (Fin (n_even r))) :
    IsTorusSeparatedEven r w ↔
      (∃ π : Equiv.Perm (Fin (r - 1)), w = stripPerm r hr π) ∨
      (∃ π : Equiv.Perm (Fin (r - 1)), w = stripPermMirror r hr π) := by
  have hr1 : 1 ≤ r := by omega
  have hLpos : (0 : ℤ) < 2 * (r : ℤ) := by omega
  constructor
  · intro hw
    rcases square_tiling_dichotomy hLpos (rotSet_isSquareTiling hr hw) with hH | hV
    · exact Or.inl (even_torus_of_horiz_periodic hr hw hH)
    · right
      have hw_rev : IsTorusSeparatedEven r (permReverse w) :=
        (isTorusSeparatedEven_permReverse hr1 w).mpr hw
      have hrot_rev : ∀ u v : ℤ, (u, v) ∈ rotSet r (permReverse w) ↔ (-v, -u) ∈ rotSet r w := by
        intro u v
        constructor
        · rintro ⟨p, hp, hpeq⟩
          rw [torusCentersEven_permReverse hr1 w] at hp
          refine ⟨(-p.1, p.2), hp, ?_⟩
          have h1 : p.1 + p.2 = u := congrArg Prod.fst hpeq
          have h2 : p.1 - p.2 = v := congrArg Prod.snd hpeq
          unfold rotPt
          exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
        · rintro ⟨p, hp, hpeq⟩
          refine ⟨(-p.1, p.2), (torusCentersEven_permReverse hr1 w _).mpr (by simpa using hp), ?_⟩
          have h1 : p.1 + p.2 = -v := congrArg Prod.fst hpeq
          have h2 : p.1 - p.2 = -u := congrArg Prod.snd hpeq
          unfold rotPt
          exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
      have hH_rev : ∀ s : ℤ × ℤ,
          s ∈ rotSet r (permReverse w) ↔ (s.1 + 2 * (r : ℤ), s.2) ∈ rotSet r (permReverse w) := by
        intro ⟨u, v⟩
        rw [hrot_rev u v, hrot_rev (u + 2 * (r : ℤ)) v]
        have hstep := hV (-v, -(u + 2 * (r : ℤ)))
        have hadd : -(u + 2 * (r : ℤ)) + 2 * (r : ℤ) = -u := by ring
        rw [hadd] at hstep
        exact hstep.symm
      obtain ⟨π, hπ⟩ := even_torus_of_horiz_periodic hr hw_rev hH_rev
      refine ⟨π, ?_⟩
      unfold stripPermMirror
      rw [← hπ]
      ext i
      simp [permReverse]
  · rintro (⟨π, rfl⟩ | ⟨π, rfl⟩)
    · exact stripPerm_isTorusSeparatedEven r hr π
    · exact stripPermMirror_isTorusSeparatedEven r hr π

/-- **Proposition 4 (Predicate Form):**
For every `r ≥ 2`, `IsTorusSeparatedEven r w ↔ IsEvenStripPerm r w ∨ IsEvenStripPermMirror r w`. -/
theorem even_torus_separated_classification (r : ℕ) (hr : 2 ≤ r)
    (w : Equiv.Perm (Fin (n_even r))) :
    IsTorusSeparatedEven r w ↔ IsEvenStripPerm r w ∨ IsEvenStripPermMirror r w := by
  rw [isEvenStripPerm_iff_exists_stripPerm hr w,
    isEvenStripPermMirror_iff_exists_stripPermMirror hr w]
  exact even_torus_separated_iff_stripPerm r hr w

/-- **Proposition 4 (Exact Count = `2 * (r - 1)!`):**
For every `r ≥ 2`, exactly `2 * (r - 1)!` permutations of `Fin (2r^2 - 1)` are torus-separated. -/
theorem even_torus_separated_card (r : ℕ) (hr : 2 ≤ r) :
    Nat.card { w : Equiv.Perm (Fin (n_even r)) // IsTorusSeparatedEven r w } =
      2 * Nat.factorial (r - 1) := by
  let f : Bool × Equiv.Perm (Fin (r - 1)) →
      { w : Equiv.Perm (Fin (n_even r)) // IsTorusSeparatedEven r w } :=
    fun x => ⟨if x.1 then stripPermMirror r hr x.2 else stripPerm r hr x.2, by
      cases hx : x.1
      · simpa using stripPerm_isTorusSeparatedEven r hr x.2
      · simpa using stripPermMirror_isTorusSeparatedEven r hr x.2⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    have hv : (f x₁).val = (f x₂).val := congrArg Subtype.val h
    exact stripFamilyMap_injective r hr (Subtype.ext hv)
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    rcases (even_torus_separated_iff_stripPerm r hr w).mp hw with ⟨π, rfl⟩ | ⟨π, rfl⟩
    · exact ⟨(false, π), rfl⟩
    · exact ⟨(true, π), rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm]
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]

end MinimalProlific
