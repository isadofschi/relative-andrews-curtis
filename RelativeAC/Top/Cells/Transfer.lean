/-
Copyright (c) 2026 Iván Sadofschi Costa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Sadofschi Costa, Claude (Anthropic)
-/
import RelativeAC.Top.Cells.PunctCell

/-!
# Two characteristic maps of one cell: comparison of the attaching maps

Let `Ψ₁`, `Ψ₂` be two characteristic maps of one cell `E`, attached to `V`, and let `F ⊆ V` be closed. Let
`A_i = free Ψ_i F` be the open set of the points `p` of the boundary sphere with `Ψ_i p ∉ F`. The homeomorphism `Ψ₂⁻¹ Ψ₁` of
the open cube need not extend to the boundary, and `A₁`, `A₂` need not be homeomorphic. But they are homotopy equivalent
over `V ∖ F`; `exists_transfer` proves the half which is used: there are maps `κ : A₂ → A₁` and `κ' : A₁ → A₂` with
`κ' κ ≃ id` and `Ψ₂ κ' ≃ Ψ₁` as maps to `V ∖ F`.

Proof. For a continuous `τ` on the sphere with `τ < 1` on `A₁`, let `κ' p` be the `Ψ₂`-direction of the point
`Ψ₁(t p)`, `τ p < t < 1`; this is defined, and not in `Ψ₂⁻¹ F`, if `τ` is close to `1` (`exists_shell`, applied to the
`Ψ₂`-cone over `F`). In the same way `κ q` is the `Ψ₁`-direction of `Ψ₂(s q)`, with `s` so close to `1` that
this point is outside the compact set `{Ψ₁(t p), t ≤ τ p}`. Then the segment on the `Ψ₁`-ray from `Ψ₂(s q)` to the
point which defines `κ'(κ q)` stays in the region where the `Ψ₂`-direction is defined.
-/

open Set Metric Topology unitInterval

namespace RelativeAC.Top

variable {X : Type} [TopologicalSpace X] [T2Space X] {V W : Set X} {n : ℕ}

local notation "𝕊" n => sphere (0 : Fin n → ℝ) 1

/-- The points of the boundary sphere which are not mapped into `F`. -/
def free (Ψ : (Fin n → ℝ) → X) (F : Set X) : Set (𝕊 n) := {p | Ψ p ∉ F}

namespace AttachedCell

variable {Ψ : (Fin n → ℝ) → X}

/-! ### Polar coordinates in the open cell -/

omit [TopologicalSpace X] [T2Space X] in
theorem norm_smul_sphere (p : 𝕊 n) {t : ℝ} (ht : 0 ≤ t) : ‖t • (p : Fin n → ℝ)‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_of_nonneg ht]

omit [T2Space X] in
theorem ray_mem (h : AttachedCell V W Ψ) (p : 𝕊 n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Ψ (t • (p : Fin n → ℝ)) ∈ W \ V := by
  rw [← h.cell_eq]
  exact ⟨_, mem_ball_zero_iff.2 ((norm_smul_sphere p h0).trans_lt h1), rfl⟩

omit [T2Space X] in
theorem continuous_ray (h : AttachedCell V W Ψ) :
    Continuous fun z : (𝕊 n) × I => Ψ ((z.2 : ℝ) • (z.1 : Fin n → ℝ)) := by
  refine h.continuousOn.comp_continuous (by fun_prop) fun z => ?_
  rw [mem_closedBall_zero_iff, norm_smul_sphere _ z.2.2.1]
  exact z.2.2.2

omit [T2Space X] in
theorem continuous_ray' (h : AttachedCell V W Ψ) {T : Type*} [TopologicalSpace T] {f : T → 𝕊 n} {t : T → ℝ}
    (hf : Continuous f) (ht : Continuous t) (h0 : ∀ x, 0 ≤ t x) (h1 : ∀ x, t x ≤ 1) :
    Continuous fun x => Ψ (t x • (f x : Fin n → ℝ)) := by
  refine h.continuousOn.comp_continuous (by fun_prop) fun z => ?_
  rw [mem_closedBall_zero_iff, norm_smul_sphere _ (h0 z)]
  exact h1 z

/-- Direction and radius of a point of the open cell without its centre. -/
noncomputable def polar (h : AttachedCell V W Ψ) : C(((W \ V) \ {Ψ 0} : Set X), (𝕊 n) × ℝ) where
  toFun x := (⟨‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖⁻¹ • (h.punctCellHomeo.symm x : Fin n → ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.punctCellHomeo.symm x).2.2)⟩,
    ‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖)
  continuous_toFun := by
    have h1 : Continuous fun x => (h.punctCellHomeo.symm x : Fin n → ℝ) :=
      continuous_subtypeVal.comp h.punctCellHomeo.symm.continuous
    have h2 : Continuous fun x => ‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖⁻¹ :=
      h1.norm.inv₀ fun x => norm_ne_zero_iff.2 (h.punctCellHomeo.symm x).2.2
    exact ((h2.smul h1).subtype_mk _).prodMk h1.norm

theorem polar_pos (h : AttachedCell V W Ψ) (x : ((W \ V) \ {Ψ 0} : Set X)) : 0 < (h.polar x).2 :=
  norm_pos_iff.2 (h.punctCellHomeo.symm x).2.2

theorem polar_lt_one (h : AttachedCell V W Ψ) (x : ((W \ V) \ {Ψ 0} : Set X)) : (h.polar x).2 < 1 :=
  mem_ball_zero_iff.1 (h.punctCellHomeo.symm x).2.1

theorem ray_polar (h : AttachedCell V W Ψ) (x : ((W \ V) \ {Ψ 0} : Set X)) :
    Ψ ((h.polar x).2 • ((h.polar x).1 : Fin n → ℝ)) = x := by
  have h1 : (h.polar x).2 • ((h.polar x).1 : Fin n → ℝ) = h.punctCellHomeo.symm x := by
    show ‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖ • (‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖⁻¹ •
      (h.punctCellHomeo.symm x : Fin n → ℝ)) = _
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h.punctCellHomeo.symm x).2.2), one_smul]
  rw [h1]
  exact congrArg Subtype.val (h.punctCellHomeo.apply_symm_apply x)

theorem polar_eq (h : AttachedCell V W Ψ) (x : ((W \ V) \ {Ψ 0} : Set X)) (p : 𝕊 n) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (e : Ψ (t • (p : Fin n → ℝ)) = x) : h.polar x = (p, t) := by
  have hn := norm_smul_sphere p h0.le
  have h2 : (h.punctCellHomeo.symm x : Fin n → ℝ) = t • (p : Fin n → ℝ) := by
    refine h.injOn (h.punctCellHomeo.symm x).2.1 (mem_ball_zero_iff.2 (hn.trans_lt h1)) ?_
    exact (congrArg Subtype.val (h.punctCellHomeo.apply_symm_apply x)).trans e.symm
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖⁻¹ • (h.punctCellHomeo.symm x : Fin n → ℝ) = p
    rw [h2, hn, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  · show ‖(h.punctCellHomeo.symm x : Fin n → ℝ)‖ = t
    rw [h2, hn]

/-- The retraction is `Ψ` of the direction. -/
theorem retr_eq (h : AttachedCell V W Ψ) (x : ((W \ V) \ {Ψ 0} : Set X)) :
    (h.retr ⟨x, h.punctCell_subset x.2⟩ : X) = Ψ (h.polar x).1 := by
  have h0 := h.polar_pos x
  have h1 := h.polar_lt_one x
  have hn := norm_smul_sphere (h.polar x).1 h0.le
  have hb : (h.polar x).2 • ((h.polar x).1 : Fin n → ℝ) ∈ closedBall (0 : Fin n → ℝ) 1 :=
    mem_closedBall_zero_iff.2 (hn.trans_le h1.le)
  have h2 : (⟨x, h.punctCell_subset x.2⟩ : punct W Ψ) =
      ⟨Ψ ((h.polar x).2 • ((h.polar x).1 : Fin n → ℝ)), by
        rw [h.ray_polar x]
        exact h.punctCell_subset x.2⟩ := Subtype.ext (h.ray_polar x).symm
  rw [h2, h.coe_retr_apply hb, hn, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-! ### Shells -/

omit [T2Space X] in
/-- For a closed set `B` with `B ∩ V ⊆ F` there is a continuous `τ` on the sphere, equal to `1` exactly over `F`, such that
the points `Ψ(t p)`, `t > τ p`, are not in `B`. -/
theorem exists_shell (h : AttachedCell V W Ψ) {F B : Set X} (hF : IsClosed F) (hB : IsClosed B)
    (hBV : B ∩ V ⊆ F) : ∃ τ : C(𝕊 n, ℝ), (∀ p, 0 < τ p) ∧ (∀ p : 𝕊 n, Ψ p ∉ F → τ p < 1) ∧
      (∀ p : 𝕊 n, Ψ p ∈ F → τ p = 1) ∧ ∀ (p : 𝕊 n) (t : ℝ), τ p < t → t ≤ 1 → Ψ (t • (p : Fin n → ℝ)) ∉ B := by
  have h1Ψ : Continuous fun z : (𝕊 n) × I => Ψ (z.1 : Fin n → ℝ) :=
    (h.continuousOn.comp_continuous continuous_subtypeVal fun p => sphere_subset_closedBall p.2).comp
      continuous_fst
  let N : Set ((𝕊 n) × I) := (fun z : (𝕊 n) × I => Ψ ((z.2 : ℝ) • (z.1 : Fin n → ℝ))) ⁻¹' B ∪
    ({z | Ψ (z.1 : Fin n → ℝ) ∈ F} ∩ {z | z.2 = 1}) ∪ {z | z.2 = 0}
  have hN : IsClosed N := ((hB.preimage h.continuous_ray).union
    ((hF.preimage h1Ψ).inter (isClosed_eq continuous_snd continuous_const))).union
      (isClosed_eq continuous_snd continuous_const)
  have h0N : ∀ p : 𝕊 n, (p, (0 : I)) ∈ N := fun p => Or.inr rfl
  have hd : ∀ (p : 𝕊 n) (t : I), dist (p, (1 : I)) (p, t) = 1 - t := fun p t => by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (show (0:ℝ) ≤ ((1 : I) : ℝ) - (t : ℝ) from sub_nonneg.2 t.2.2)]
    rfl
  have hle : ∀ p : 𝕊 n, infDist (p, (1 : I)) N ≤ 1 := fun p =>
    (infDist_le_dist_of_mem (h0N p)).trans_eq (by rw [hd]; simp)
  refine ⟨⟨fun p => 1 - infDist (p, (1 : I)) N / 2, ?_⟩, fun p => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p t ht h1 hBt => ?_⟩
  · have : Continuous fun p : 𝕊 n => infDist (p, (1 : I)) N :=
      (continuous_infDist_pt N).comp (Continuous.prodMk_left 1)
    fun_prop
  · have := hle p
    show 0 < 1 - infDist (p, (1 : I)) N / 2
    linarith
  · have h2 : (p, (1 : I)) ∉ N := by
      rintro ((h2 | h2) | h2)
      · have h3 : Ψ p ∈ B := by simpa using h2
        exact hp (hBV ⟨h3, h.mapsTo p.2⟩)
      · exact hp h2.1
      · exact one_ne_zero (α := I) h2
    have h3 := (hN.notMem_iff_infDist_pos ⟨_, h0N p⟩).1 h2
    show 1 - infDist (p, (1 : I)) N / 2 < 1
    linarith
  · have h2 : (p, (1 : I)) ∈ N := Or.inl (Or.inr ⟨hp, rfl⟩)
    show 1 - infDist (p, (1 : I)) N / 2 = 1
    rw [infDist_zero_of_mem h2]
    norm_num
  · change 1 - infDist (p, (1 : I)) N / 2 < t at ht
    have h3 := hle p
    have h4 : (p, (⟨t, by linarith, h1⟩ : I)) ∈ N := Or.inl (Or.inl hBt)
    have h5 := infDist_le_dist_of_mem (x := (p, (1 : I))) h4
    rw [hd] at h5
    change _ ≤ 1 - t at h5
    have h6 := infDist_nonneg (x := (p, (1 : I))) (s := N)
    linarith

/-! ### The transfer -/

/-- `Ψ` as a map `free Ψ F → V ∖ F`. -/
def attach (h : AttachedCell V W Ψ) (F : Set X) : C(free Ψ F, (V \ F : Set X)) where
  toFun p := ⟨Ψ p, h.mapsTo p.1.2, p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (h.continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) fun p => sphere_subset_closedBall p.1.2) _

end AttachedCell

theorem exists_transfer {Ψ₁ Ψ₂ : (Fin n → ℝ) → X} (h₁ : AttachedCell V W Ψ₁) (h₂ : AttachedCell V W Ψ₂)
    {F : Set X} (hF : IsClosed F) :
    ∃ (κ : C(free Ψ₂ F, free Ψ₁ F)) (κ' : C(free Ψ₁ F, free Ψ₂ F)),
      (κ'.comp κ).Homotopic (ContinuousMap.id _) ∧ ((h₂.attach F).comp κ').Homotopic (h₁.attach F) := by
  -- the `Ψ₂`-cone over `F`
  let B₂ : Set X := ((fun z : (𝕊 n) × I => Ψ₂ ((z.2 : ℝ) • (z.1 : Fin n → ℝ))) ''
    {z | Ψ₂ (z.1 : Fin n → ℝ) ∈ F}) ∪ {Ψ₂ 0}
  have hc2 : Continuous fun z : (𝕊 n) × I => Ψ₂ (z.1 : Fin n → ℝ) :=
    (h₂.continuousOn.comp_continuous continuous_subtypeVal fun p => sphere_subset_closedBall p.2).comp
      continuous_fst
  have hB₂ : IsClosed B₂ :=
    ((hF.preimage hc2).isCompact.image h₂.continuous_ray).isClosed.union isClosed_singleton
  have hB₂V : B₂ ∩ V ⊆ F := by
    rintro _ ⟨⟨z, hz, rfl⟩ | hx, hV⟩
    · rcases z.2.2.2.lt_or_eq with h | h
      · exact absurd hV (h₂.ray_mem z.1 z.2.2.1 h).2
      · have hz' : Ψ₂ (z.1 : Fin n → ℝ) ∈ F := hz
        simpa [h] using hz'
    · rw [mem_singleton_iff.1 hx] at hV
      exact absurd hV (h₂.cell_notMem (mem_ball_self one_pos))
  obtain ⟨τ, hτ0, hτ1, hτF, hτB⟩ := h₁.exists_shell hF hB₂ hB₂V
  -- the region of the `Ψ₁`-rays inside the shell
  let B₁ : Set X := ((fun z : (𝕊 n) × I => Ψ₁ ((z.2 : ℝ) • (z.1 : Fin n → ℝ))) ''
    {z | (z.2 : ℝ) ≤ τ z.1}) ∪ {Ψ₁ 0}
  have hB₁ : IsClosed B₁ := by
    have h3 : IsClosed {z : (𝕊 n) × I | (z.2 : ℝ) ≤ τ z.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (h3.isCompact.image h₁.continuous_ray).isClosed.union isClosed_singleton
  have hB₁V : B₁ ∩ V ⊆ F := by
    rintro _ ⟨⟨z, hz, rfl⟩ | hx, hV⟩
    · rcases z.2.2.2.lt_or_eq with h | h
      · exact absurd hV (h₁.ray_mem z.1 z.2.2.1 h).2
      · by_contra hc
        have h4 : Ψ₁ (z.1 : Fin n → ℝ) ∉ F := by simpa [h] using hc
        have h5 := hτ1 _ h4
        have h6 : (z.2 : ℝ) ≤ τ z.1 := hz
        linarith
    · rw [mem_singleton_iff.1 hx] at hV
      exact absurd hV (h₁.cell_notMem (mem_ball_self one_pos))
  obtain ⟨ρ, hρ0, hρ1, -, hρB⟩ := h₂.exists_shell hF hB₁ hB₁V
  -- the `Ψ₂`-direction on the open shell `D`
  let D : Type := {z : (𝕊 n) × ℝ // τ z.1 < z.2 ∧ z.2 < 1}
  let y : C(D, ((W \ V) \ {Ψ₂ 0} : Set X)) :=
    ⟨fun z => ⟨Ψ₁ (z.1.2 • (z.1.1 : Fin n → ℝ)),
        h₁.ray_mem z.1.1 ((hτ0 _).trans z.2.1).le z.2.2, fun e => hτB _ _ z.2.1 z.2.2.le (Or.inr e)⟩,
      (h₁.continuous_ray' (by fun_prop) (by fun_prop) (fun z => ((hτ0 _).trans z.2.1).le)
        (fun z => z.2.2.le)).subtype_mk _⟩
  have hy : ∀ z : D, Ψ₂ ((h₂.polar (y z)).1 : Fin n → ℝ) ∉ F := fun z hz =>
    hτB _ _ z.2.1 z.2.2.le (Or.inl ⟨((h₂.polar (y z)).1,
      ⟨(h₂.polar (y z)).2, (h₂.polar_pos _).le, (h₂.polar_lt_one _).le⟩), hz, h₂.ray_polar (y z)⟩)
  let G : C(D, free Ψ₂ F) :=
    ⟨fun z => ⟨(h₂.polar (y z)).1, hy z⟩,
      (continuous_fst.comp (h₂.polar.continuous.comp y.continuous)).subtype_mk _⟩
  have hmem1 : ∀ p : free Ψ₁ F, τ p.1 < (1 + τ p.1) / 2 ∧ (1 + τ p.1) / 2 < 1 := fun p => by
    have := hτ1 _ p.2
    constructor <;> linarith
  have hmem2 : ∀ z : D, z.1.1 ∈ free Ψ₁ F := fun z hz => by
    have h3 := hτF _ hz
    have h4 := z.2.1
    have h5 := z.2.2
    linarith
  have hmem3 : ∀ q : free Ψ₂ F, Ψ₂ (((1 + ρ q.1) / 2) • (q.1 : Fin n → ℝ)) ∈ (W \ V) \ {Ψ₁ 0} :=
    fun q => by
      have h3 := hρ1 _ q.2
      have h4 := hρ0 q.1
      exact ⟨h₂.ray_mem q.1 (by linarith) (by linarith), fun e =>
        hρB q.1 _ (by linarith) (by linarith) (Or.inr e)⟩
  let mid : C(free Ψ₁ F, D) :=
    ⟨fun p => ⟨(p.1, (1 + τ p.1) / 2), hmem1 p⟩, Continuous.subtype_mk (by fun_prop) hmem1⟩
  let pr : C(D, free Ψ₁ F) :=
    ⟨fun z => ⟨z.1.1, hmem2 z⟩, (continuous_fst.comp continuous_subtypeVal).subtype_mk hmem2⟩
  -- the `Ψ₁`-coordinates of `Ψ₂(s q)`
  let x : C(free Ψ₂ F, ((W \ V) \ {Ψ₁ 0} : Set X)) :=
    ⟨fun q => ⟨Ψ₂ (((1 + ρ q.1) / 2) • (q.1 : Fin n → ℝ)), hmem3 q⟩,
      (h₂.continuous_ray' (by fun_prop) (by fun_prop)
        (fun q => by have := hρ0 q.1; linarith)
        (fun q => by have := hρ1 _ q.2; linarith)).subtype_mk hmem3⟩
  have hx : ∀ q, τ (h₁.polar (x q)).1 < (h₁.polar (x q)).2 := fun q => by
    by_contra hc
    have h3 := hρ1 _ q.2
    exact hρB q.1 ((1 + ρ q.1) / 2) (by linarith) (by linarith) (Or.inl ⟨((h₁.polar (x q)).1,
      ⟨(h₁.polar (x q)).2, (h₁.polar_pos _).le, (h₁.polar_lt_one _).le⟩), not_lt.1 hc,
        h₁.ray_polar (x q)⟩)
  let L : C(free Ψ₂ F, D) :=
    ⟨fun q => ⟨h₁.polar (x q), hx q, h₁.polar_lt_one _⟩,
      (h₁.polar.continuous.comp x.continuous).subtype_mk _⟩
  have hGL : G.comp L = ContinuousMap.id _ := by
    ext1 q
    apply Subtype.ext
    have h3 := hρ1 _ q.2
    have h4 := hρ0 q.1
    have h5 := h₂.polar_eq (y (L q)) q.1 (t := (1 + ρ q.1) / 2) (by linarith) (by linarith)
      (h₁.ray_polar (x q)).symm
    exact congrArg Prod.fst h5
  have hmid : (mid.comp pr).Homotopic (ContinuousMap.id D) := by
    have ha : Continuous fun v : I × ((𝕊 n) × ℝ) =>
        (v.2.1, (1 - (v.1 : ℝ)) * ((1 + τ v.2.1) / 2) + v.1 * v.2.2) := by fun_prop
    have hm : ∀ w : I × D, τ w.2.1.1 < (1 - (w.1 : ℝ)) * ((1 + τ w.2.1.1) / 2) + w.1 * w.2.1.2 ∧
        (1 - (w.1 : ℝ)) * ((1 + τ w.2.1.1) / 2) + w.1 * w.2.1.2 < 1 := by
      rintro ⟨⟨l, l0, l1⟩, ⟨⟨p, t⟩, h3, h4⟩⟩
      simp only at h3 h4 ⊢
      constructor
      · rcases l1.lt_or_eq with h | rfl
        · nlinarith
        · linarith
      · rcases l1.lt_or_eq with h | rfl
        · nlinarith
        · linarith
    refine ⟨{ toFun := fun w => ⟨(w.2.1.1, (1 - (w.1 : ℝ)) * ((1 + τ w.2.1.1) / 2) + w.1 * w.2.1.2), hm w⟩
              continuous_toFun := (ha.comp (continuous_fst.prodMk
                (continuous_subtypeVal.comp continuous_snd))).subtype_mk hm
              map_zero_left := fun z => Subtype.ext (Prod.ext rfl (by simp [mid, pr]))
              map_one_left := fun z => Subtype.ext (Prod.ext rfl (by simp)) }⟩
  refine ⟨pr.comp L, G.comp mid, ?_, ?_⟩
  · have h3 : ((G.comp (mid.comp pr)).comp L).Homotopic ((G.comp (ContinuousMap.id D)).comp L) :=
      ((ContinuousMap.Homotopic.refl G).comp hmid).comp (ContinuousMap.Homotopic.refl L)
    rw [ContinuousMap.comp_id, hGL] at h3
    exact h3
  · -- `(t, p) ↦ r₂(Ψ₁(u p))`, `u` from `(1 + τ p)/2` to `1`
    let u : I × free Ψ₁ F → ℝ := fun w => (1 - (w.1 : ℝ)) * ((1 + τ w.2.1) / 2) + w.1
    have hu : ∀ w, τ w.2.1 < u w ∧ u w ≤ 1 := by
      rintro ⟨⟨l, l0, l1⟩, p⟩
      have h3 := hτ1 _ p.2
      simp only [u]
      constructor <;> nlinarith
    have huc : Continuous u := by fun_prop
    have huB := fun w => hτB w.2.1 (u w) (hu w).1 (hu w).2
    have hW : ∀ w, Ψ₁ (u w • (w.2.1 : Fin n → ℝ)) ∈ punct W Ψ₂ := fun w =>
      ⟨h₁.mem_total (mem_closedBall_zero_iff.2 ((AttachedCell.norm_smul_sphere _
        ((hτ0 _).trans (hu w).1).le).trans_le (hu w).2)), fun e => huB w (Or.inr e)⟩
    have hcW : Continuous fun w => (⟨_, hW w⟩ : punct W Ψ₂) :=
      (h₁.continuous_ray' (by fun_prop) huc (fun w => ((hτ0 _).trans (hu w).1).le)
        (fun w => (hu w).2)).subtype_mk _
    have hone : ∀ w, u w = 1 → (h₂.retr ⟨_, hW w⟩ : X) = Ψ₁ (w.2.1 : Fin n → ℝ) := by
      intro w hw
      have h3 : Ψ₁ (u w • (w.2.1 : Fin n → ℝ)) = Ψ₁ (w.2.1 : Fin n → ℝ) := by rw [hw, one_smul]
      have h4 : Ψ₁ (u w • (w.2.1 : Fin n → ℝ)) ∈ V := h3 ▸ h₁.mapsTo w.2.1.2
      rw [h₂.retr_of_mem h4]
      exact h3
    have hlt : ∀ w (hw : u w < 1), (h₂.retr ⟨_, hW w⟩ : X) =
        Ψ₂ ((h₂.polar (y ⟨(w.2.1, u w), (hu w).1, hw⟩)).1 : Fin n → ℝ) := fun w hw =>
      h₂.retr_eq (y ⟨(w.2.1, u w), (hu w).1, hw⟩)
    have hnF : ∀ w, (h₂.retr ⟨_, hW w⟩ : X) ∉ F := by
      intro w
      rcases (hu w).2.lt_or_eq with hw | hw
      · rw [hlt w hw]
        exact hy _
      · rw [hone w hw]
        exact w.2.2
    refine ⟨{ toFun := fun w => ⟨h₂.retr ⟨_, hW w⟩, (h₂.retr ⟨_, hW w⟩).2, hnF w⟩
              continuous_toFun :=
                (continuous_subtypeVal.comp (h₂.retr.continuous.comp hcW)).subtype_mk _
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · apply Subtype.ext
      have h3 : u (0, p) = (1 + τ p.1) / 2 := by simp [u]
      have h4 := hτ1 _ p.2
      refine (hlt (0, p) (by rw [h3]; linarith)).trans ?_
      have h5 : (⟨(p.1, u (0, p)), (hu (0, p)).1, by rw [h3]; linarith⟩ : D) = mid p :=
        Subtype.ext (Prod.ext rfl h3)
      exact congrArg (fun z => Ψ₂ ((h₂.polar (y z)).1 : Fin n → ℝ)) h5
    · apply Subtype.ext
      exact hone (1, p) (by simp [u])

end RelativeAC.Top
