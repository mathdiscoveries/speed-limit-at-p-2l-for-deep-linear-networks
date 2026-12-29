/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchattenPDeepLinearCriticalExponents.CriticalSet

/-!
# The largest alignment

The first part of Theorem C2 of the written proof, for `L ≥ 2`, `1 < p < ∞`, a target of rank `r ≥
1` and widths at least `r`: the largest value `jmax` of the alignment over weights with nonzero
layers, its attainment by a member of the set `K`, and the maximising part of `K` as the members
with this value.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem IsCompactSVD.sval_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (i : ℕ) :
    sval M i = if h : i < r then s ⟨i, h⟩ else 0 := by
  have h1 := hM.2.2.2.2
  change M = dec U s V at h1
  rw [h1]
  exact sval_dec hM.1 hM.2.1 (fun i => (hM.2.2.2.1 i).le) hM.2.2.1 i

theorem rank_dec {m n : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a : Fin r → ℝ} (ha : ∀ i, a i ≠ 0) : (dec U a V).rank = r := by
  refine le_antisymm ?_ ?_
  · rw [dec, Matrix.mul_assoc]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · have h1 : Uᵀ * dec U a V * V = Matrix.diagonal a := by
      rw [Matrix.mul_assoc, dec_mul_frame hV, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h2 : (Matrix.diagonal a).rank = r := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 _), Fintype.card_fin]
      rw [Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.2 fun i _ => ha i).isUnit
    calc r = (Matrix.diagonal a).rank := h2.symm
      _ = (Uᵀ * dec U a V * V).rank := by rw [h1]
      _ ≤ (Uᵀ * dec U a V).rank := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _

theorem IsCompactSVD.rank_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) : M.rank = r := by
  rw [show M = dec U s V from hM.2.2.2.2]
  exact rank_dec hM.1 hM.2.1 fun i => (hM.2.2.2.1 i).ne'

theorem IsCompactSVD.alignMax_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (p : ℝ≥0) :
    alignMax L p M = (∑ i, s i ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) := by
  rw [alignMax, hM.rank_eq, ← Fin.sum_univ_eq_sum_range (fun i => sval M i ^ ((p : ℝ) / (p - L)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hM.sval_eq, dite_eq_left i.2]

/-- Used to write down members of `K`, by completing chosen singular directions to a frame. -/
theorem exists_singular_frame (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (e : Fin k ↪ Fin r) (hk : ∀ j, k ≤ h j) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ, IsSingularFrame M (fun i => s (e i)) Q ∧
      Q 0 = V.submatrix id e ∧ Q (Fin.last L) = U.submatrix id e := by
  obtain ⟨hU, hV, -, -, hMe⟩ := hM
  have hsub : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ), Aᵀ * A = 1 →
      (A.submatrix id e)ᵀ * A.submatrix id e = 1 := by
    intro m A hA
    ext i j
    have := congrFun (congrFun hA (e i)) (e j)
    rw [Matrix.mul_apply] at this ⊢
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp
  let Q₀ : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ := fun j =>
    (1 : Matrix (Fin (h j)) (Fin (h j)) ℝ).submatrix id (Fin.castLE (hk j))
  let Q := Function.update (Function.update Q₀ 0 (V.submatrix id e)) (Fin.last L) (U.submatrix id e)
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega
  have hQ0 : Q 0 = V.submatrix id e := by
    simp only [Q]; rw [Function.update_of_ne h0, Function.update_self]
  have hQL : Q (Fin.last L) = U.submatrix id e := by simp only [Q]; rw [Function.update_self]
  refine ⟨Q, ⟨fun j => ?_, ?_, ?_⟩, hQ0, hQL⟩
  · by_cases hj : j = Fin.last L
    · subst hj; rw [hQL]; exact hsub U hU
    by_cases hj0 : j = 0
    · subst hj0; rw [hQ0]; exact hsub V hV
    have : Q j = Q₀ j := by simp only [Q]; rw [Function.update_of_ne hj, Function.update_of_ne hj0]
    rw [this]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Q₀, Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    simp [eq_comm]
  · rw [hQ0, hQL]
    have h1 : M * V = U * Matrix.diagonal s := by
      rw [hMe, Matrix.mul_assoc, hV, Matrix.mul_one]
    ext a b
    have := congrFun (congrFun h1 a) (e b)
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this
  · rw [hQ0, hQL]
    have h1 : Mᵀ * U = V * Matrix.diagonal s := by
      have : Mᵀ = dec V s U := by rw [hMe]; exact dec_transpose U s V
      rw [this, dec_mul_frame hU]
    ext a b
    have := congrFun (congrFun h1 a) (e b)
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this

theorem sum_le_rpow_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : ∑ i ∈ S, x i ≤ (∑ i ∈ S, x i ^ a) ^ (1 / a) := by
  set T := ∑ i ∈ S, x i ^ a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hx i hi) _
  rcases hT0.eq_or_lt with h0 | h0
  · have h1 : ∀ i ∈ S, x i = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => Real.rpow_nonneg (hx i hi) a).1 h0.symm i hi
      exact (Real.rpow_eq_zero (hx i hi) ha.ne').1 this
    rw [Finset.sum_eq_zero h1]; exact Real.rpow_nonneg hT0 _
  have h1 : ∀ i ∈ S, x i ≤ T ^ (1 / a) := fun i hi => by
    have h2 : x i ^ a ≤ T := Finset.single_le_sum (fun i hi => Real.rpow_nonneg (hx i hi) a) hi
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (hx i hi) _) h2 (show 0 ≤ 1 / a by positivity)
    rwa [← Real.rpow_mul (hx i hi), mul_one_div_cancel ha.ne', Real.rpow_one] at h3
  calc ∑ i ∈ S, x i ≤ ∑ i ∈ S, x i ^ a * (T ^ (1 / a)) ^ (1 - a) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases (hx i hi).eq_or_lt with h2 | h2
        · rw [← h2, Real.zero_rpow ha.ne', zero_mul]
        calc x i = x i ^ a * x i ^ (1 - a) := by rw [← Real.rpow_add h2]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2.le (h1 i hi) (by linarith))
              (Real.rpow_nonneg h2.le _)
    _ = _ := by
        rw [← Finset.sum_mul, ← hT, ← Real.rpow_mul h0.le]
        nth_rewrite 1 [← Real.rpow_one T]
        rw [← Real.rpow_add h0]; congr 1; field_simp; ring

theorem frob_le_shallow (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : p ≤ L)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    frob M (net W) ≤ sval M 0 * ∏ l, schatten p (lay W l) := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpp.ne'
  rw [frob_comm]
  have h1 := frob_le_mul (p := ∞) (by simp) (net W) M
  rw [schatten_top, dnorm, ite_eq_left rfl, mul_comm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sval_nonneg _ _))
  refine le_trans ?_ (schatten_net_le hL hp0 W)
  have h2 := sum_le_rpow_sum Finset.univ (fun i : Fin (h 0) => sval (net W) i) (fun i _ => sval_nonneg _ _)
    (a := (p : ℝ) / L) (by positivity) ((div_le_one hLr).2 (by exact_mod_cast hpL))
  rw [schatten, ite_eq_right (ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hL.ne')), toReal_div_nat]
  exact h2

theorem one_lt_div_nat (hL : 0 < L) {p : ℝ≥0} (hpL : L < p) : (1 : ℝ≥0∞) < p / (L : ℝ≥0∞) := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hL.ne')) (Or.inl (ENNReal.natCast_ne_top L)), one_mul]
  exact_mod_cast hpL

theorem dnorm_div_nat (hL : 0 < L) {p : ℝ≥0} (hpL : L < p) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    dnorm (p / (L : ℝ≥0∞)) M = alignMax L p M := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpl : (L : ℝ) < p := by exact_mod_cast hpL
  have h2 : (p : ℝ) - L ≠ 0 := by linarith
  have h3 : ((p : ℝ) / L) / (p / L - 1) = p / (p - L) := by
    field_simp
  have h4 : ((p : ℝ) / L - 1) / (p / L) = (p - L) / p := by
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
  rw [(isCompactSVD_svd M).alignMax_eq, dnorm,
    ite_eq_right (ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hL.ne')), toReal_div_nat]
  change (∑ i : Fin n, sval M i ^ ((p : ℝ) / L / (p / L - 1))) ^ (((p : ℝ) / L - 1) / (p / L)) = _
  rw [h3, h4, sum_sval_svd M (f := fun x => x ^ ((p : ℝ) / (p - L)))
    (Real.zero_rpow (div_ne_zero (by linarith) h2))]

theorem frob_le_deep (hL : 0 < L) {p : ℝ≥0} (hpL : L < p)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    frob M (net W) ≤ alignMax L p M * ∏ l, schatten p (lay W l) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    have : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg L) hpL
    exact_mod_cast this.ne'
  rw [← dnorm_div_nat hL hpL]
  exact (frob_le_mul (one_lt_div_nat hL hpL) M (net W)).trans
    (mul_le_mul_of_nonneg_left (schatten_net_le hL hp0 W) (dnorm_nonneg _ _))

/-- The largest value of the alignment in Theorem C2: `alignMax L p M` if `p > L`, and the largest
singular value of `M` if `p ≤ L`. -/
def jmax (L : ℕ) {m n : ℕ} (p : ℝ≥0) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if L < p then alignMax L p M else sval M 0

theorem frob_le_jmax (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) : frob M (net W) ≤ jmax L p M * ∏ l, schatten p (lay W l) := by
  rw [jmax]
  split_ifs with h1
  · exact frob_le_deep hL h1 M W
  · exact frob_le_shallow hL hp (not_lt.1 h1) M W

theorem jmax_nonneg (hL : 0 < L) {p : ℝ≥0} {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ jmax L p M := by
  rw [jmax]
  split_ifs with h1
  · rw [← dnorm_div_nat hL h1]; exact dnorm_nonneg _ _
  · exact sval_nonneg _ _

theorem align_le_jmax (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) : align p M W ≤ jmax L p M := by
  rcases (Finset.prod_nonneg fun l (_ : l ∈ Finset.univ) => schatten_nonneg p (lay W l)).eq_or_lt with h0 | h0
  · rw [align]
    change _ / ∏ l, schatten p (lay W l) ≤ _
    rw [← h0, div_zero]; exact jmax_nonneg hL M
  · exact (div_le_iff₀ h0).2 (frob_le_jmax hL hp M W)

/-- Attainment in Theorem C2, by a member of `K`. -/
theorem exists_critical_jmax (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∃ W : Layers h, W ∈ criticalSet p M ∧ align p M W = jmax L p M := by
  have hL0 : 0 < L := by omega
  rw [jmax]
  split_ifs with h1
  · obtain ⟨Q, hQ, -⟩ := exists_singular_frame hL0 hM (Function.Embedding.refl _) hw
    have h2 := critical_set_description hL hr M U s V hM hw p hp h1.ne'
    refine ⟨_, (h2.1 _).2 ⟨r, Function.Embedding.refl _, Q, hr, le_rfl, hQ, rfl⟩, ?_⟩
    rw [h2.2 r _ Q hr hQ, hM.alignMax_eq]; rfl
  · let e : Fin 1 ↪ Fin r := ⟨fun _ => ⟨0, hr⟩, fun a b _ => Subsingleton.elim a b⟩
    obtain ⟨Q, hQ, -⟩ := exists_singular_frame hL0 hM e fun j => hr.trans_le (hw j)
    have hQ' : IsSingularFrame M (fun _ => s ⟨0, hr⟩) Q := hQ
    have hs0 := hM.2.2.2.1 ⟨0, hr⟩
    have h3 := diag_critical hL hp (Q := Q) (σ := fun _ => 1) (fun _ => one_pos) (by simp) hs0 (M := M)
      (by simpa only [Real.one_rpow, mul_one] using hQ')
    refine ⟨_, h3.1, ?_⟩
    rw [h3.2, hM.sval_eq, dite_eq_left hr]

theorem maxCriticalSet_eq (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    maxCriticalSet p M = {W : Layers h | W ∈ criticalSet p M ∧ align p M W = jmax L p M} := by
  obtain ⟨W₀, h1, h2⟩ := exists_critical_jmax (h := h) hL hp hr hM hw
  ext W
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h3, le_antisymm (align_le_jmax (by omega) hp M W) (h2 ▸ h4 W₀ h1)⟩
  · rintro ⟨h3, h4⟩
    exact ⟨h3, fun W' _ => h4 ▸ align_le_jmax (by omega) hp M W'⟩

theorem jmax_pos (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) : 0 < jmax L p M := by
  obtain ⟨W₀, h1, h2⟩ := exists_critical_jmax (h := h) hL hp hr hM hw
  rw [← h2, criticalSet_align (by omega) (coe_gt hp) h1]
  exact ((mem_criticalSet_iff (by omega) (coe_gt hp)).1 h1).1

/-- Describes the maximising part of `K` by the pairing alone, for the stability in Theorem C2. -/
theorem max_iff (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hj : 0 < jmax L p M) {Z : Layers h} :
    (Z ∈ criticalSet p M ∧ align p M Z = jmax L p M) ↔
      (∀ l, schatten p (lay Z l) ≤ 1) ∧ jmax L p M ≤ frob M (net Z) := by
  have hp1 := coe_gt hp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun l => (criticalSet_schatten hL hp1 h1 l).le, by rw [← h2, criticalSet_align hL hp1 h1]⟩
  · rintro ⟨h1, h2⟩
    have h3 : Z ∈ criticalSet p M := by
      refine (mem_criticalSet_iff hL hp1).2 ⟨hj.trans_le h2, fun l => ⟨h1 l, ?_⟩⟩
      refine le_trans ?_ h2
      rw [← (sdir_spec hp1 (grad M Z l)).2]
      set X := sdir p (grad M Z l) with hX
      have h4 : frob (grad M Z l) X = frob M (net (Function.update Z l X)) :=
        (layerPairing_eq M Z l X).symm
      rw [h4]
      refine (frob_le_jmax hL hp M _).trans ?_
      have h5 : ∏ j, schatten p (lay (Function.update Z l X) j) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun _ _ => schatten_nonneg _ _) fun j _ => ?_
        by_cases hjl : j = l
        · subst hjl
          have : lay (Function.update Z j X) j = X := congrArg Matrix.of (Function.update_self j X Z)
          rw [this]; exact (sdir_spec hp1 _).1
        · have : lay (Function.update Z l X) j = lay Z j := congrArg Matrix.of (Function.update_of_ne hjl X Z)
          rw [this]; exact h1 j
      calc _ ≤ jmax L p M * 1 := mul_le_mul_of_nonneg_left h5 hj.le
        _ = _ := mul_one _
    refine ⟨h3, le_antisymm (align_le_jmax hL hp M Z) ?_⟩
    rw [criticalSet_align hL hp1 h3]; exact h2

end

/-- **Theorem C2, the largest alignment.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `rank
M ≥ 1`. Over all weights with nonzero layers, the largest value of `J_p` is `s_1`, the largest singular
value of `M`, if `p ≤ L`, and `J_p^max` if `p > L`. The largest value is attained, also by members of
`K`, so the maximising part of `K` consists of the members of `K` with this value. -/
theorem alignment_maximum {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    (p ≤ L → IsGreatest {a | ∃ W : Layers h, (∀ l, W l ≠ 0) ∧ align p M W = a} (s ⟨0, hr⟩) ∧
      (maxCriticalSet p M).Nonempty ∧
      maxCriticalSet p M = {W : Layers h | W ∈ criticalSet p M ∧ align p M W = s ⟨0, hr⟩}) ∧
    (L < p → IsGreatest {a | ∃ W : Layers h, (∀ l, W l ≠ 0) ∧ align p M W = a} (alignMax L p M) ∧
      alignMax L p M = (∑ i, s i ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) ∧
      (maxCriticalSet p M).Nonempty ∧
      maxCriticalSet p M = {W : Layers h | W ∈ criticalSet p M ∧ align p M W = alignMax L p M}) := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  obtain ⟨W₀, h1, h2⟩ := exists_critical_jmax (h := h) hL hp hr hM hw
  have hne : ∀ l, W₀ l ≠ 0 := fun l h0 =>
    (grad_ne_zero_lay ((mem_criticalSet_iff hL0 hp1).1 h1).1.ne' l).2 h0
  have hgr : IsGreatest {a | ∃ W : Layers h, (∀ l, W l ≠ 0) ∧ align p M W = a} (jmax L p M) :=
    ⟨⟨W₀, hne, h2⟩, by rintro _ ⟨W, -, rfl⟩; exact align_le_jmax hL0 hp M W⟩
  have hS := maxCriticalSet_eq (h := h) hL hp hr hM hw
  have hSn : (maxCriticalSet (h := h) p M).Nonempty := ⟨W₀, by rw [hS]; exact ⟨h1, h2⟩⟩
  constructor
  · intro hpL
    have e : jmax L p M = s ⟨0, hr⟩ := by rw [jmax, ite_eq_right (not_lt.2 hpL), hM.sval_eq, dite_eq_left hr]
    rw [e] at hgr hS
    exact ⟨hgr, hSn, hS⟩
  · intro hpL
    have e : jmax L p M = alignMax L p M := by rw [jmax, ite_eq_left hpL]
    rw [e] at hgr hS
    exact ⟨hgr, hM.alignMax_eq p, hSn, hS⟩

end SchattenPDeepLinearCriticalExponents
