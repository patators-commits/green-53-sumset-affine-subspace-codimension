module

public import GreenSumsetAffineSubspaceCodimension.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

@[expose] public section

open Finset Function

open scoped Pointwise

noncomputable section

namespace Green53

variable {n k : ℕ}

lemma twice (x : V n) : x + x = 0 := by
  funext i
  exact (by decide : ∀ a : F, a + a = 0) (x i)

lemma cancel_two (x y : V n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [twice, add_zero]
      _ = y := by rw [← add_assoc, h, zero_add]
  · rintro rfl
    exact twice x

lemma ker_found {W : Type} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {s : Set (V n)} {c : ℕ}
    (L : V n →ₗ[F] W)
    (hs : ∀ x, L x = 0 → x ∈ s)
    (hc : Module.finrank F W ≤ c) : Found s c := by
  refine ⟨AffineSubspace.mk' (0 : V n) (LinearMap.ker L), ?_, ?_⟩
  · intro x hx
    change x - (0 : V n) ∈ LinearMap.ker L at hx
    rw [sub_zero, LinearMap.mem_ker] at hx
    exact hs x hx
  · rw [AffineSubspace.direction_mk']
    have hdim : Module.finrank F (V n) = n := by
      unfold V
      rw [Module.finrank_pi, Fintype.card_fin]
    have hr : Module.finrank F (LinearMap.range L) ≤ c :=
      le_trans (Submodule.finrank_le (LinearMap.range L)) hc
    calc
      n = Module.finrank F (V n) := hdim.symm
      _ = Module.finrank F (LinearMap.range L) +
          Module.finrank F (LinearMap.ker L) :=
        (LinearMap.finrank_range_add_finrank_ker L).symm
      _ = Module.finrank F (LinearMap.ker L) +
          Module.finrank F (LinearMap.range L) := Nat.add_comm _ _
      _ ≤ Module.finrank F (LinearMap.ker L) + c :=
        Nat.add_le_add_left hr _

lemma dense (A : Fin k → Set (V n))
    (h : (⋃ i, A i) = Set.univ) :
    ∃ i, ∃ s : Finset (V n),
      (∀ x ∈ s, x ∈ A i) ∧
      (Fintype.card (V n) : ℤ) ≤ (k : ℤ) * s.card := by
  classical
  let s : Fin k → Finset (V n) :=
    fun i => univ.filter fun x => x ∈ A i
  have hu (x : V n) : ∃ i, x ∈ A i := by
    apply Set.mem_iUnion.mp
    rw [h]
    exact Set.mem_univ x
  obtain ⟨j, _⟩ := hu 0
  obtain ⟨i, _, hi⟩ :=
    exists_max_image (univ : Finset (Fin k))
      (fun i => (s i).card) ⟨j, mem_univ j⟩
  refine ⟨i, s i, fun x hx => (mem_filter.mp hx).2, ?_⟩
  have he : univ.biUnion s = (univ : Finset (V n)) := by
    ext x
    obtain ⟨a, ha⟩ := hu x
    exact iff_of_true
      (mem_biUnion.mpr
        ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
      (mem_univ _)
  have hb : Fintype.card (V n) ≤ k * (s i).card := by
    calc
      _ = (univ.biUnion s).card := by rw [he, card_univ]
      _ ≤ ∑ j, (s j).card := by apply card_biUnion_le
      _ ≤ ∑ _j : Fin k, (s i).card := sum_le_sum hi
      _ = _ := by simp
  exact_mod_cast hb

lemma ambient_pos (n : ℕ) : 0 < (Fintype.card (V n) : ℤ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V n))

lemma size_pos {s : Finset (V n)} {m : ℤ}
    (h : (Fintype.card (V n) : ℤ) ≤ m * s.card) :
    0 < (s.card : ℤ) := by
  have ht : 0 < s.card := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.cast_zero, mul_zero] at h
    exact (ambient_pos n).not_ge h
  exact_mod_cast ht

lemma sg_add (x y : F) : sg (x + y) = sg x * sg y := by
  by_cases hx : x = 0
  · simp [hx, sg]
  by_cases hy : y = 0
  · simp [hy, sg]
  have h := (by decide :
    ∀ a b : F, a ≠ 0 → b ≠ 0 → a + b = 0) x y hx hy
  norm_num [sg, h, hx, hy]

lemma χadd (a x y : V n) :
    χ a (x + y) = χ a x * χ a y := by
  simp only [χ, map_add, sg_add]

lemma χsym (a x : V n) : χ a x = χ x a := by
  apply congrArg sg
  change (∑ i, a i * x i) = ∑ i, x i * a i
  exact sum_congr rfl fun i _ => mul_comm _ _

@[simp] lemma χzero (a : V n) : χ a 0 = 1 := by
  simp [χ, sg]

@[simp] lemma zeroχ (x : V n) : χ 0 x = 1 := by
  rw [χsym, χzero]

lemma signs (a x : V n) : χ a x = 1 ∨ χ a x = -1 := by
  unfold χ sg
  split <;> simp

lemma orth (x : V n) (h : x ≠ 0) : ∑ a, χ a x = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hn
    apply h
    funext j
    exact Classical.byContradiction fun hj => hn ⟨j, hj⟩
  let u : V n := fun j => if j = i then 1 else 0
  have hu : dot u x = x i := by
    change (∑ j, u j * x j) = x i
    simp [u, ite_mul]
  have hn : χ u x = -1 := by simp [χ, sg, hu, hi]
  have e := Equiv.sum_comp (Equiv.addRight u) (fun a => χ a x)
  change (∑ a, χ (a + u) x) = ∑ a, χ a x at e
  have ht (a : V n) : χ (a + u) x = -χ a x := by
    rw [χsym, χadd, χsym x a, χsym x u, hn]
    ring
  simp only [ht, sum_neg_distrib] at e
  linarith

lemma wn (s : Finset (V n)) (a : V n) : 0 ≤ w s a :=
  sq_nonneg _

lemma wzero (s : Finset (V n)) :
    w s 0 = (s.card : ℤ) ^ 2 := by
  simp [w, coeff]

lemma expand (s : Finset (V n)) (f : V n → ℤ) (x : V n) :
    corr (fun a => f a * coeff s a) x =
      ∑ y ∈ s, corr f (y + x) := by
  unfold corr coeff
  simp only [mul_sum, sum_mul, χadd, mul_assoc]
  rw [sum_comm]

lemma delta (x : V n) :
    corr (fun _ => 1) x =
      if x = 0 then (Fintype.card (V n) : ℤ) else 0 := by
  by_cases h : x = 0
  · subst x
    simp [corr]
  · simp [corr, h, orth x h]

lemma inversion (s : Finset (V n)) (x : V n) :
    corr (coeff s) x =
      if x ∈ s then (Fintype.card (V n) : ℤ) else 0 := by
  have h := expand s (fun _ => 1) x
  simp only [one_mul, delta, cancel_two] at h
  simpa using h

lemma parseval (s : Finset (V n)) :
    (∑ a, w s a) = (Fintype.card (V n) : ℤ) * s.card := by
  calc
    _ = corr (fun a => coeff s a * coeff s a) 0 := by
      simp [corr, w, pow_two]
    _ = ∑ y ∈ s, corr (coeff s) (y + 0) := expand s (coeff s) 0
    _ = ∑ _y ∈ s, (Fintype.card (V n) : ℤ) := by
      refine sum_congr rfl ?_
      intro y hy
      rw [add_zero, inversion, if_pos hy]
    _ = _ := by simp [mul_comm]

lemma grow {A B : Set (V n)} {s : Finset (V n)}
    {f : V n → ℤ}
    (hs : ∀ x ∈ s, x ∈ A)
    (hf : ∀ x, corr f x ≠ 0 → x ∈ B) :
    ∀ x, corr (fun a => f a * coeff s a) x ≠ 0 →
      x ∈ B + A := by
  intro x hx
  rw [expand] at hx
  by_contra hn
  apply hx
  refine sum_eq_zero ?_
  intro y hy
  by_contra he
  apply hn
  refine ⟨y + x, hf _ he, y, hs y hy, ?_⟩
  change (y + x) + y = x
  rw [add_comm (y + x) y, ← add_assoc, twice, zero_add]

lemma double_mem {A : Set (V n)} {s : Finset (V n)}
    (hs : ∀ x ∈ s, x ∈ A) :
    ∀ x, corr (w s) x ≠ 0 → x ∈ A + A := by
  have he : w s = fun a => coeff s a * coeff s a := by
    funext a
    exact pow_two _
  rw [he]
  apply grow hs
  intro x hx
  rw [inversion] at hx
  by_cases h : x ∈ s
  · exact hs x h
  · exact (hx (if_neg h)).elim

lemma four_mem {A : Set (V n)} {s : Finset (V n)}
    (hs : ∀ x ∈ s, x ∈ A) :
    ∀ x, corr (fun a => (w s a) ^ 2) x ≠ 0 →
      x ∈ (A + A) + (A + A) := by
  intro x hx
  have he : (fun a => (w s a) ^ 2) =
      fun a => w s a * coeff s a * coeff s a := by
    funext a
    unfold w
    ring
  rw [he] at hx
  rw [← add_assoc (A + A) A A]
  exact grow hs (grow hs (double_mem hs)) x hx

lemma detect (f r : V n → ℤ) (x : V n) (l b : ℤ)
    (hb : (∑ a, r a) ≤ b)
    (ht : (∑ a : V n, if a = 0 then b else 0) <
      ∑ a, (l * (f a * χ a x) + r a)) :
    corr f x ≠ 0 := by
  intro h
  unfold corr at h
  rw [sum_add_distrib, ← mul_sum, h, mul_zero, zero_add] at ht
  have he : b < ∑ a, r a := by simpa using ht
  exact (not_lt_of_ge hb) he

theorem half_density {A : Set (V n)} {s : Finset (V n)}
    (hs : ∀ x ∈ s, x ∈ A)
    (hm : (Fintype.card (V n) : ℤ) ≤ 2 * s.card) :
    Found (A + A) 1 := by
  have ht := size_pos hm
  by_cases hd : ∃ d, d ≠ 0 ∧ 0 < w s d
  · obtain ⟨d, hd, hp⟩ := hd
    refine ker_found (dot d) ?_ (by simp)
    intro x hx
    apply double_mem hs
    refine detect (w s) (w s) x 1 (2 * w s 0) ?_ ?_
    · rw [parseval, wzero]
      nlinarith only [mul_le_mul_of_nonneg_right hm ht.le]
    · apply sum_lt_sum
      · intro a _
        by_cases h : a = 0
        · subst a
          simp [two_mul]
        · rw [ite_eq_right h]
          have hw := wn s a
          rcases signs a x with e | e <;> rw [e] <;> linarith
      · refine ⟨d, mem_univ _, ?_⟩
        have hh : χ d x = 1 := by simp [χ, sg, hx]
        rw [ite_eq_right hd, hh, mul_one, one_mul]
        exact add_pos hp hp
  · refine ker_found (0 : V n →ₗ[F] F) ?_ (by simp)
    intro x _
    apply double_mem hs
    rw [corr, sum_eq_single_of_mem (0 : V n) (mem_univ _)]
    · rw [zeroχ, mul_one, wzero]
      positivity
    · intro a _ ha
      have hz : w s a = 0 :=
        le_antisymm
          (le_of_not_gt fun hp => hd ⟨a, ha, hp⟩)
          (wn s a)
      rw [hz, zero_mul]

theorem green_one : Works 1 0 := by
  intro n A h _
  have ha (x : V n) : x ∈ A 0 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ i, A i by rw [h]; exact Set.mem_univ x)
    rwa [Subsingleton.elim i 0] at hi
  refine ⟨0, ker_found (0 : V n →ₗ[F] (Fin 0 → F))
    ?_ (by simp)⟩
  intro x _
  exact ⟨x, ha x, 0, ha 0, add_zero x⟩

theorem green_two : Works 2 1 := by
  intro n A h _
  obtain ⟨i, s, hs, hm⟩ := dense A h
  refine ⟨i, half_density hs ?_⟩
  simpa using hm

theorem green_two_sharp : ¬ Works 2 0 := by
  classical
  intro h
  let e : F ≃ Fin 2 := Equiv.refl _
  let A : Fin 2 → Set (V 1) := fun i => {x | e (x 0) = i}
  have hu : (⋃ i, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨e (x 0), rfl⟩
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    change e (x 0) = i at hi
    change e (x 0) = j at hj
    exact hij (hi.symm.trans hj)
  obtain ⟨i, S, hs, hr⟩ := h 1 A hu hd
  have hz (x : V 1) (hx : x ∈ S) : x = 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := hs hx
    change e (a 0) = i at ha
    change e (b 0) = i at hb
    have he : a = b := by
      funext j
      rw [Subsingleton.elim j 0]
      exact e.injective (ha.trans hb.symm)
    change a + b = x at hab
    exact hab.symm.trans (by rw [he, twice])
  by_cases hn : (S : Set (V 1)).Nonempty
  · obtain ⟨p, hp⟩ := hn
    have he : S = AffineSubspace.mk' p (⊥ : Submodule F (V 1)) := by
      apply SetLike.ext
      intro x
      change x ∈ S ↔ x - p ∈ (⊥ : Submodule F (V 1))
      rw [Submodule.mem_bot, sub_eq_zero]
      constructor
      · intro hx
        exact (hz x hx).trans (hz p hp).symm
      · rintro rfl
        exact hp
    rw [he, AffineSubspace.direction_mk'] at hr
    simp at hr
  · have he : S = ⊥ := by
      apply bot_unique
      intro x hx
      exact (hn ⟨x, hx⟩).elim
    simp [he] at hr

theorem bogolyubov_four (n k : ℕ) (A : Fin k → Set (V n))
    (h : (⋃ i, A i) = Set.univ) :
    ∃ i, Found ((A i + A i) + (A i + A i)) (k ^ 2) := by
  classical
  obtain ⟨i, s, hs, hm⟩ := dense A h
  have ht := size_pos hm
  let P : ℤ := (Fintype.card (V n) : ℤ) * s.card
  let q : ℤ := (k : ℤ) ^ 2
  have hp : 0 < P := mul_pos (ambient_pos n) ht
  have hq : 0 ≤ q := sq_nonneg _
  have mass : (∑ a, w s a) = P := parseval s
  let D : Finset (V n) := univ.filter fun a => P ≤ q * w s a
  have hcard : (D.card : ℤ) ≤ q := by
    apply le_of_mul_le_mul_right _ hp
    calc
      (D.card : ℤ) * P = ∑ _a ∈ D, P := by simp
      _ ≤ ∑ a ∈ D, q * w s a := by
        apply sum_le_sum
        intro a ha
        exact (mem_filter.mp ha).2
      _ ≤ ∑ a, q * w s a := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ D)
        intro a _ _
        exact mul_nonneg hq (wn s a)
      _ = q * P := by rw [← mul_sum, mass]
  let L : V n →ₗ[F] (↥D → F) :=
    LinearMap.pi fun a : ↥D => dot a.val
  refine ⟨i, ker_found L ?_ ?_⟩
  · intro x hx
    apply four_mem hs
    refine detect (fun a => (w s a) ^ 2)
      (fun a => P * w s a) x q (q * (w s 0) ^ 2) ?_ ?_
    · have hl : P ≤ (k : ℤ) * w s 0 := by
        rw [wzero, pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hm ht.le
      rw [← mul_sum, mass]
      change P * P ≤ (k : ℤ) ^ 2 * (w s 0) ^ 2
      rw [← mul_pow, pow_two]
      exact mul_le_mul hl hl hp.le (hp.le.trans hl)
    · apply sum_lt_sum
      · intro a _
        have hw := wn s a
        by_cases ha : a = 0
        · subst a
          rw [ite_eq_left rfl, zeroχ, mul_one]
          exact le_add_of_nonneg_right (mul_nonneg hp.le hw)
        rw [ite_eq_right ha]
        rcases signs a x with e | e
        · rw [e]
          positivity
        · by_cases hd : a ∈ D
          · have he : dot a x = 0 := congrFun hx ⟨a, hd⟩
            simp [χ, sg, he] at e
          · have hl : q * w s a ≤ P := by
              apply le_of_not_ge
              intro hh
              exact hd (mem_filter.mpr ⟨mem_univ _, hh⟩)
            rw [e]
            nlinarith only [mul_le_mul_of_nonneg_right hl hw]
      · refine ⟨0, mem_univ _, ?_⟩
        rw [ite_eq_left rfl, zeroχ, mul_one]
        have hw : 0 < w s 0 := by
          rw [wzero]
          positivity
        exact lt_add_of_pos_right _ (mul_pos hp hw)
  · rw [Module.finrank_pi, Fintype.card_coe]
    dsimp [q] at hcard
    exact_mod_cast hcard

theorem green_53_small :
    ∀ k : ℕ, k ≤ 2 → Works k (k - 1) := by
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · intro n A h _
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp
      (show (0 : V n) ∈ ⋃ i, A i by
        rw [h]
        exact Set.mem_univ _)
    exact Fin.elim0 i
  · exact green_one
  · exact green_two

end Green53

open Green53
