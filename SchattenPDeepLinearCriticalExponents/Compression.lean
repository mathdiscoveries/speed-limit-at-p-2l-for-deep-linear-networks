/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.DiagPath

/-!
# Compression at four times

To compare paths of different hidden widths, retain the prefix images at four times
and the transposed suffix images at one of them. This preserves the four products
and bounds the steepest rate at the selected time by the original rate.
-/

@[expose] public section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal
noncomputable section
namespace SchattenPDeepLinearCriticalExponents
namespace Compression
variable {m n k d : ℕ}

/-- A partial isometry between the auxiliary and original layer spaces, in orthonormal bases of the two subspaces. -/
def Frame (E : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∃ (r : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin k) (Fin r) ℝ),
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ E = U * Vᵀ

/-- Sum of the indicated powers of the singular values, including zero padding up to the column count. -/
def mass (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) := ∑ i : Fin n, sval A i ^ a

theorem mass_trans {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) :
    mass a Aᵀ = mass a A := by
  unfold mass
  conv_lhs => rw [← svd_eq A, dec_transpose]
  rw [sum_sval_dec (svdV_orth A) (svdU_orth A) (fun i => sval_nonneg A i)
    (fun x => x ^ a) (Real.zero_rpow ha.ne')]
  exact (sum_sval_svd A (f := fun x => x ^ a) (Real.zero_rpow ha.ne')).symm

theorem mass_lift {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin k) (Fin n) ℝ} (hV : Vᵀ * V = 1) : mass a (A * Vᵀ) = mass a A := by
  have eq : A * Vᵀ = dec (svdU A) (fun i : Fin (svdK A) => sval A i) (V * svdV A) := by
    conv_lhs => rw [← svd_eq A]
    simp only [dec, Matrix.transpose_mul, Matrix.mul_assoc]
  have ort : (V * svdV A)ᵀ * (V * svdV A) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, svdV_orth]
  unfold mass
  rw [eq, sum_sval_dec (svdU_orth A) ort (fun i => sval_nonneg A i)
    (fun x => x ^ a) (Real.zero_rpow ha.ne')]
  exact (sum_sval_svd A (f := fun x => x ^ a) (Real.zero_rpow ha.ne')).symm

theorem mass_pad {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) (hn : n ≤ d) :
    mass a A = ∑ i : Fin d, sval A i ^ a :=
  sum_castLE hn (fun i => sval A i ^ a) fun i hi => by rw [sval_of_le A hi, Real.zero_rpow ha.ne']

theorem mass_right {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ)
    {E : Matrix (Fin n) (Fin k) ℝ} (he : Frame E) : mass a (A * E) ≤ mass a A := by
  obtain ⟨r, U, V, hu, hv, rfl⟩ := he
  rw [← Matrix.mul_assoc, mass_lift ha _ hv, mass_pad ha _ (Nat.le_add_right r n),
    mass_pad ha A (Nat.le_add_left n r)]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (sval_nonneg _ _) (sval_mul_orth_le A hu i) ha.le

theorem mass_le {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ)
    {E : Matrix (Fin m) (Fin d) ℝ} {F : Matrix (Fin n) (Fin k) ℝ} (he : Frame E) (hf : Frame F) :
    mass a (Eᵀ * A * F) ≤ mass a A := by
  refine (mass_right ha _ hf).trans ?_
  rw [← mass_trans ha (Eᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (mass_right ha _ he).trans_eq (mass_trans ha A)

theorem norms {p : ℝ≥0∞} (hp : 1 < p) (hf : p ≠ ∞) (A : Matrix (Fin m) (Fin n) ℝ)
    {E : Matrix (Fin m) (Fin d) ℝ} {F : Matrix (Fin n) (Fin k) ℝ} (he : Frame E) (hg : Frame F) :
    schatten p (Eᵀ * A * F) ≤ schatten p A ∧ dnorm p (Eᵀ * A * F) ≤ dnorm p A := by
  have h1 := one_lt_toReal hp hf
  have h2 := sub_pos.mpr h1
  have h3 := zero_lt_one.trans h1
  simp only [schatten, dnorm, ite_eq_right hf]
  constructor
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) _)
      (mass_le h3 A he hg) (by positivity)
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) _)
      (mass_le (div_pos h3 h2) A he hg) (by positivity)

/-- The identity between endpoint spaces with equal dimension indices. -/
def ident (e : n = k) : Matrix (Fin n) (Fin k) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.cast e.symm)

theorem ident_self (e : n = n) : ident e = 1 := by ext; rfl

theorem ident_props (e : n = k) :
    Frame (ident e) ∧ (ident e)ᵀ * ident e = 1 ∧ ident e * (ident e)ᵀ = 1 := by
  subst k
  rw [ident_self]
  exact ⟨⟨n, 1, 1, by simp, by simp, by simp⟩, by simp, by simp⟩

variable {L : ℕ} {h g : Fin (L + 1) → ℕ}

/-- The auxiliary widths reserve four copies of the input space and one of the output space at each hidden layer. -/
def Wide (g : Fin (L + 1) → ℕ) : Prop :=
  ∀ k, k ≠ 0 → k ≠ Fin.last L → g k = 4 * g 0 + g (Fin.last L)

/-- One map from the auxiliary space to the original space at each boundary of the layers. -/
abbrev Change (h g : Fin (L + 1) → ℕ) := (k : Fin (L+1)) → Matrix (Fin (h k)) (Fin (g k)) ℝ

/-- Choose subspaces from the four prefix images and the transposed suffix image at the first sample. -/
theorem exists_map (e₀ : h 0 = g 0) (eL : h (Fin.last L) = g (Fin.last L)) (hg : Wide g)
    (X : Fin 4 → Layers h) :
    ∃ E : Change h g, (∀ k, Frame (E k)) ∧ E 0 = ident e₀ ∧ E (Fin.last L) = ident eL ∧
    (∀ k i, E k * (E k)ᵀ * pre (X i) k = pre (X i) k) ∧
    ∀ k, suf (X 0) k * (E k * (E k)ᵀ) = suf (X 0) k := by
  have hx : ∀ k, ∃ E : Matrix (Fin (h k)) (Fin (g k)) ℝ, Frame E ∧
      (∀ e : h k = g k, E = ident e) ∧
      (∀ i, E * Eᵀ * pre (X i) k = pre (X i) k) ∧
      suf (X 0) k * (E * Eᵀ) = suf (X 0) k := by
    intro k
    by_cases e : h k = g k
    · exact ⟨ident e, (ident_props e).1, fun _ => rfl, fun _ => by rw [(ident_props e).2.2, Matrix.one_mul],
        by rw [(ident_props e).2.2, Matrix.mul_one]⟩
    have hk := hg k (by rintro rfl; exact e e₀) (by rintro rfl; exact e eL)
    let j : ((Fin 4 × Fin (h 0)) ⊕ Fin (h (Fin.last L))) ≃ Fin (g k) :=
      Fintype.equivFinOfCardEq (by simp [hk, e₀, eL])
    let A : Matrix (Fin (h k)) (Fin (g k)) ℝ := Matrix.of fun a b =>
      Sum.elim (fun z => pre (X z.1) k a z.2) (fun i => (suf (X 0) k)ᵀ a i) (j.symm b)
    let E := svdU A * (svdV A)ᵀ
    have hh : E * Eᵀ * A = A := by
      have hs := svd_eq A
      unfold E
      conv_lhs => rhs; rw [← hs]
      conv_rhs => rw [← hs]
      simp only [dec, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (svdU A)ᵀ, svdU_orth, Matrix.one_mul,
        ← Matrix.mul_assoc (svdV A)ᵀ, svdV_orth, Matrix.one_mul]
    refine ⟨E, ⟨_, _, _, svdU_orth A, svdV_orth A, rfl⟩, fun he => (e he).elim, ?_, ?_⟩
    · intro i
      ext a b
      have hh' := congrFun (congrFun hh a) (j (.inl (i,b)))
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl] using hh'
    · apply Matrix.transpose_injective
      rw [Matrix.transpose_mul, Matrix.transpose_mul E, Matrix.transpose_transpose]
      ext a b
      have hh' := congrFun (congrFun hh a) (j (.inr b))
      simpa only [Matrix.mul_apply, A, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inr] using hh'
  choose E hE he hp hs using hx
  exact ⟨E, hE, he _ e₀, he _ eL, hp, hs⟩

/-- Apply the chosen maps on the input side and their transposes on the output side of each layer. -/
def compress (E : Change h g) (X : Layers h) : Layers g :=
  fun l => (E l.succ)ᵀ * lay X l * E l.castSucc

theorem lay_compress (E : Change h g) (X : Layers h) (l : Fin L) :
    lay (compress E X) l = (E l.succ)ᵀ * lay X l * E l.castSucc := rfl

theorem pre_compress (E : Change h g) (X : Layers h)
    (he : (E 0)ᵀ * E 0 = 1) (hp : ∀ k, E k * (E k)ᵀ * pre X k = pre X k) (k : Fin (L+1)) :
    pre (compress E X) k = (E k)ᵀ * pre X k * E 0 := by
  induction k using Fin.induction with
  | zero => simp [he]
  | succ l ih =>
    rw [pre_succ, ih, lay_compress, pre_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E l.castSucc), ← Matrix.mul_assoc (E l.castSucc * _), hp]

theorem suf_compress (E : Change h g) (X : Layers h)
    (he : (E (Fin.last L))ᵀ * E (Fin.last L) = 1) (hs : ∀ k, suf X k * (E k * (E k)ᵀ) = suf X k)
    (k : Fin (L+1)) : suf (compress E X) k = (E (Fin.last L))ᵀ * suf X k * E k := by
  induction k using Fin.reverseInduction with
  | last => simp [he]
  | cast l ih =>
    rw [suf_castSucc, ih, lay_compress, suf_castSucc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E l.succ), ← Matrix.mul_assoc (suf X l.succ), hs]

theorem cast_target (e₀ : n = k) (eL : m = d) (M : Matrix (Fin d) (Fin k) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (p : ℝ≥0∞) (L : ℕ) :
    let N := M.submatrix (Fin.cast eL) (Fin.cast e₀)
    let Q := (ident eL)ᵀ * P * ident e₀
    speedLimit L p N = speedLimit L p M ∧ schatten 2 N = schatten 2 M ∧
    schatten 2 (N - P) = schatten 2 (M - Q) ∧
    frob M Q = frob N P ∧ frob Q Q = frob P P ∧
    M = (ident eL)ᵀ * N * ident e₀ := by
  subst k d
  simp only [ident_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  repeat' constructor

theorem grad_compress (E : Change h g) (X : Layers h)
    (he : E 0 * (E 0)ᵀ = 1) (hl : E (Fin.last L) * (E (Fin.last L))ᵀ = 1)
    (hp : ∀ k, pre (compress E X) k = (E k)ᵀ * pre X k * E 0)
    (hs : ∀ k, suf (compress E X) k = (E (Fin.last L))ᵀ * suf X k * E k)
    (N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) :
    grad (res ((E (Fin.last L))ᵀ * N * E 0) 1 (compress E X)) (compress E X) l =
    (E l.succ)ᵀ * grad (res N 1 X) X l * E l.castSucc := by
  simp only [grad, res, one_smul, net_eq_pre, hp, hs, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E (Fin.last L)), hl, Matrix.one_mul,
    ← Matrix.mul_assoc (E 0), he, Matrix.one_mul]

/-- Select the point at which the original rate has least excess over a reference derivative. -/
theorem select {p : ℝ≥0∞} (hp : 1 < p) {N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hw : GFlow p N 1 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ u ∈ Icc a b, (b-a) * (rate p N 1 (W u) - deriv f u) ≤
      (pot N 1 (W b) - pot N 1 (W a)) - (f b - f a) := by
  have hd := hf.continuous_deriv le_rfl
  have hc := ((hw.speed hp).continuousOn_rate hp N 1).mono (show Icc a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) (hc.sub hd.continuousOn)
  refine ⟨u, hu, ?_⟩
  have hi := (hw.speed hp).intervalIntegrable_rate hp N 1 ha (ha.trans hab.le)
  have h := intervalIntegral.integral_mono_on hab.le (μ := volume)
    (f := fun _ => rate p N 1 (W u) - deriv f u) intervalIntegrable_const
    (hi.sub (hd.intervalIntegrable a b)) (fun t ht => hmin ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_sub hi (hd.intervalIntegrable a b),
    hw.pot_sub hp ha hab.le, intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable one_ne_zero t)
      (hd.intervalIntegrable a b)] at h
  exact h

/-- Keep the hitting error and the integrated bound needed to test steepest descent after passage to the limit. -/
theorem candidate {p : ℝ≥0∞} (hp : 1 < p) (hf : p ≠ ∞)
    (e₀ : h 0 = g 0) (eL : h (Fin.last L) = g (Fin.last L)) (hg : Wide g)
    (M : Matrix (Fin (g (Fin.last L))) (Fin (g 0)) ℝ)
    {W : ℝ → Layers h} (hw : Flow p (M.submatrix (Fin.cast eL) (Fin.cast e₀)) W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {f : ℝ → ℝ} (hF : ContDiff ℝ 1 f)
    (t : ℝ) :
    ∃ (Y : ℝ → Layers g) (u : ℝ), Speed p Y ∧ (∀ l, schatten p (lay (Y 0) l) ≤ schatten p (lay (W 0) l)) ∧
    schatten 2 (M - net (Y t)) = schatten 2 (M.submatrix (Fin.cast eL) (Fin.cast e₀) - net (W t)) ∧
    u ∈ Icc a b ∧ (b-a) * (rate p M 1 (Y u) - deriv f u) ≤
      (pot M 1 (Y b) - pot M 1 (Y a)) - (f b - f a) := by
  let N := M.submatrix (Fin.cast eL) (Fin.cast e₀)
  have hw' : GFlow p N 1 W := flow_iff_gflow.mp hw
  obtain ⟨u,hu,hle⟩ := select hp hw' ha hab hF
  let X : Fin 4 → Layers h := ![W u, W a, W b, W t]
  obtain ⟨E,hE,h₀,hL,hp',hs⟩ := exists_map e₀ eL hg X
  have pe := fun i => pre_compress E (X i) (by rw [h₀]; exact (ident_props e₀).2.1) (fun k => hp' k i)
  have hn (i) : net (compress E (X i)) = (ident eL)ᵀ * net (X i) * ident e₀ := by
    rw [net_eq_pre, pe, hL, h₀]; rfl
  have hpot (i) : pot M 1 (compress E (X i)) = pot N 1 (X i) := by
    have ht := (cast_target e₀ eL M (net (X i)) p L).2.2.2
    rw [pot, hn, ht.1, ht.2.1]; rfl
  refine ⟨fun s => compress E (W s), u, ?_, fun l => (norms hp hf _ (hE _) (hE _)).1, ?_, hu, ?_⟩
  · intro s v h₁ h₂ l
    rw [lay_compress, lay_compress, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (norms hp hf _ (hE _) (hE _)).1.trans (hw'.speed hp s v h₁ h₂ l)
  · change schatten 2 (M - net (compress E (X 3))) = _
    rw [hn]
    exact (cast_target e₀ eL M (net (X 3)) p L).2.2.1.symm
  · have hr : rate p M 1 (compress E (X 0)) ≤ rate p N 1 (X 0) := by
      have he : M = (E (Fin.last L))ᵀ * N * E 0 := by
        rw [hL,h₀]; exact (cast_target e₀ eL M 0 p L).2.2.2.2.2
      unfold rate
      refine Finset.sum_le_sum fun l _ => ?_
      have he' := grad_compress E (X 0) (by rw [h₀]; exact (ident_props e₀).2.2)
        (by rw [hL]; exact (ident_props eL).2.2) (pe 0)
        (suf_compress E _ (by rw [hL]; exact (ident_props eL).2.1) hs) N l
      rw [← he] at he'
      rw [he']
      exact (norms hp hf _ (hE _) (hE _)).2
    change _ ≤ (pot M 1 (compress E (X 2)) - pot M 1 (compress E (X 1))) - _
    rw [hpot, hpot]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) (sub_nonneg.mpr hab.le)).trans hle

/-- The reference potential, evaluated on the proposed ray before arrival. -/
def reference (M : Matrix (Fin m) (Fin n) ℝ) (L : ℕ) (T t : ℝ) : ℝ :=
  (t / T) ^ L * frob M M - 1 / 2 * ((t / T) ^ L * ((t / T) ^ L * frob M M))

theorem smooth (M : Matrix (Fin m) (Fin n) ℝ) (L : ℕ) (T : ℝ) :
    ContDiff ℝ 1 (reference M L T) := by unfold reference; fun_prop

/-- At a limit point of the selected times, compare the rate with the derivative along the limiting ray. -/
theorem recover {p : ℝ≥0∞} (hp : 1 < p)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    {W : ℕ → ℝ → Layers h} {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc a b)
    (hr : ∀ n, (b-a) * (rate p M 1 (W n (u n)) - deriv (reference M L T) (u n)) ≤
      (pot M 1 (W n b) - pot M 1 (W n a)) - (reference M L T b - reference M L T a))
    {Y : ℝ → Layers h} (hy : Speed p Y) (hlim : TendstoUniformlyOn W Y atTop (Icc 0 T))
    {V : Layers h} (hv : ∀ t ∈ Ioc 0 T, Y t = t • V) (hn : T ^ L • net V = M)
    (hs : ∀ l, schatten p (lay V l) ≤ 1) :
    ∃ t ∈ Ioo 0 T, ∀ l, IsSteepest p (res M 1 (Y t)) (Y t) l (V l) := by
  have ht := ha.trans (hab.trans hb)
  have hf : reference M L T = fun t => pot M 1 (t • V) := by
    funext t
    have e : net (t • V) = (t/T) ^ L • M := by
      rw [net_smul, ← hn, smul_smul, div_pow, div_mul_cancel₀ _ (pow_pos ht L).ne']
    rw [pot, e, frob_smul_left, frob_smul_right, reference]
  obtain ⟨x,hx,φ,hφ,htend⟩ := isCompact_Icc.tendsto_subseq hu
  have hx' : x ∈ Ioo 0 T := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  refine ⟨x,hx', (forall_isSteepest_iff hp M 1 _ V).mpr ⟨hs, ?_⟩⟩
  have h0 := (zero_lt_one.trans hp).ne'
  have hel : Tendsto (fun n => W (φ n) (u (φ n))) atTop (𝓝 (Y x)) := by
    refine TendstoUniformlyOn.tendsto_comp (f := Y) (s := Icc 0 T) ?_
      ((hy.continuousOn h0).mono (fun _ h => h.1) x ⟨hx'.1.le, hx'.2.le⟩)
      (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n =>
        ⟨ha.le.trans (hu _).1, (hu _).2.trans hb.le⟩⟩)
    exact fun v hv' => hφ.tendsto_atTop.eventually (hlim v hv')
  have hpot (t : ℝ) (h : t ∈ Ioc 0 T) :
      Tendsto (fun n => pot M 1 (W (φ n) t)) atTop (𝓝 (reference M L T t)) := by
    rw [hf]; dsimp only; rw [← hv t h]
    exact ((continuous_pot_right M 1).tendsto _).comp
      ((hlim.tendsto_at ⟨h.1.le,h.2⟩).comp hφ.tendsto_atTop)
  have hh := le_of_tendsto_of_tendsto
    ((((continuous_rate_right hp M 1).tendsto _).comp hel).sub
      (((smooth M L T).continuous_deriv le_rfl).tendsto x |>.comp htend) |>.const_mul (b-a))
    (((hpot b ⟨ha.trans hab,hb.le⟩).sub (hpot a ⟨ha,(hab.trans hb).le⟩)).sub_const
      (reference M L T b - reference M L T a)) (Eventually.of_forall fun n => hr (φ n))
  have hd : HasDerivAt (reference M L T) (dpot M 1 (Y x) V) x := by
    rw [hf,hv x ⟨hx'.1,hx'.2.le⟩]
    apply hasDerivAt_pot
    intro l i j
    simpa using (hasDerivAt_id' x).mul_const (V l i j)
  rw [sub_self, hd.deriv] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hab))

end Compression
end SchattenPDeepLinearCriticalExponents
