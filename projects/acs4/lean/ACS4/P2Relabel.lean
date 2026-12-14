import ACS4.Model

noncomputable section
namespace ACS4

/-! ## Invariance of the dynamics under relabelling the bodies

Throughout, `σ : Equiv.Perm Body`, bodies at masses `m ∘ σ` with positions `q` are
relabelled to bodies at masses `m` with positions `q ∘ σ.symm`. -/

theorem force_perm_relabel (σ : Equiv.Perm Body) (m : Mass) (q : State) (i : Body) :
    force m (fun j => q (σ.symm j)) i = force (m ∘ σ) q (σ.symm i) := by
  unfold force
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro k _
  have hk : σ k = i ↔ k = σ.symm i := (Equiv.eq_symm_apply σ).symm
  by_cases h : k = σ.symm i
  · have h' : σ k = i := hk.mpr h
    simp [h]
  · have h' : ¬ σ k = i := fun h2 => h (hk.mp h2)
    simp [h, h']

theorem pair_sum_perm (f : Body → Body → ℝ) (hs : ∀ i j, f i j = f j i)
    (σ : Equiv.Perm Body) :
    (∑ i : Body, ∑ j : Body, if i < j then f (σ i) (σ j) else 0) =
      ∑ i : Body, ∑ j : Body, if i < j then f i j else 0 := by
  have key : ∀ g : Body → Body → ℝ, (∀ i j, g i j = g j i) →
      (∑ i : Body, ∑ j : Body, if i ≠ j then g i j else 0) =
        2 * ∑ i : Body, ∑ j : Body, if i < j then g i j else 0 := by
    intro g hg
    simp [Fin.sum_univ_three]
    rw [hg 1 0, hg 2 0, hg 2 1]
    ring
  have h1 := key f hs
  have h2 := key (fun i j => f (σ i) (σ j)) (fun i j => hs _ _)
  have h3 : (∑ i : Body, ∑ j : Body, if i ≠ j then f (σ i) (σ j) else 0) =
      ∑ i : Body, ∑ j : Body, if i ≠ j then f i j else 0 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j : Body, if i ≠ j then f i j else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then f (σ i) j else 0)]
    apply Finset.sum_congr rfl
    intro j _
    simp
  linarith

theorem energy_relabel (σ : Equiv.Perm Body) (m : Mass) (q v : State) :
    energy m (fun j => q (σ.symm j)) (fun j => v (σ.symm j)) = energy (m ∘ σ) q v := by
  unfold energy
  have hk : (∑ i : Body, m i * ‖v (σ.symm i)‖ ^ 2) =
      ∑ k : Body, (m ∘ σ) k * ‖v k‖ ^ 2 := by
    rw [← Equiv.sum_comp σ]
    simp
  have hp := pair_sum_perm (fun i j => m i * m j / ‖q (σ.symm j) - q (σ.symm i)‖)
    (by intro i j; rw [norm_sub_rev]; ring) σ
  rw [hk, ← hp]
  simp

theorem angularMomentum_relabel (σ : Equiv.Perm Body) (m : Mass) (q v : State) :
    angularMomentum m (fun j => q (σ.symm j)) (fun j => v (σ.symm j)) =
      angularMomentum (m ∘ σ) q v := by
  unfold angularMomentum
  rw [← Equiv.sum_comp σ]
  simp

/-! ## Area under permutation -/

theorem area_perm (e : Equiv.Perm Body) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q : State, area (fun i => q (e i)) = s * area q := by
  have c0 : e 0 = 0 ∨ e 0 = 1 ∨ e 0 = 2 := by
    generalize e 0 = a; revert a; decide
  have c1 : e 1 = 0 ∨ e 1 = 1 ∨ e 1 = 2 := by
    generalize e 1 = a; revert a; decide
  have c2 : e 2 = 0 ∨ e 2 = 1 ∨ e 2 = 2 := by
    generalize e 2 = a; revert a; decide
  have n01 : e 0 ≠ e 1 := fun h => by simpa using e.injective h
  have n02 : e 0 ≠ e 2 := fun h => by simpa using e.injective h
  have n12 : e 1 ≠ e 2 := fun h => by simpa using e.injective h
  rcases c0 with h0 | h0 | h0 <;> rcases c1 with h1 | h1 | h1 <;>
    rcases c2 with h2 | h2 | h2 <;> simp only [h0, h1, h2] at n01 n02 n12 <;>
    first
    | exact absurd rfl ‹_›
    | (refine ⟨1, Or.inl rfl, fun q => ?_⟩
       simp only [area, h0, h1, h2, Complex.mul_im]
       simp <;> ring1)
    | (refine ⟨-1, Or.inr rfl, fun q => ?_⟩
       simp only [area, h0, h1, h2, Complex.mul_im]
       simp <;> ring1)

theorem middle_relabel (σ : Equiv.Perm Body) {q : State} {i : Body} (h : Middle q i) :
    Middle (fun j => q (σ.symm j)) (σ i) := by
  obtain ⟨j, k, hj, hk, hjk, θ, h0, h1, he⟩ := h
  refine ⟨σ j, σ k, ?_, ?_, ?_, θ, h0, h1, ?_⟩
  · exact fun h => hj (σ.injective h)
  · exact fun h => hk (σ.injective h)
  · exact fun h => hjk (σ.injective h)
  · simpa using he

/-! ## Relabelled orbits -/

/-- Relabel an orbit at masses `m ∘ σ` to an orbit at masses `m`:
body `i` of the new orbit is body `σ.symm i` of the old one. -/
def Orbit.relabel (σ : Equiv.Perm Body) {m : Mass} (o : Orbit (m ∘ σ)) : Orbit m where
  domain := o.domain
  isOpen_domain := o.isOpen_domain
  q := fun t i => o.q t (σ.symm i)
  v := fun t i => o.v t (σ.symm i)
  noCollision := fun t ht => (o.noCollision t ht).comp σ.symm.injective
  position_deriv := fun t ht i => o.position_deriv t ht (σ.symm i)
  velocity_deriv := fun t ht i => by
    rw [force_perm_relabel]
    exact o.velocity_deriv t ht (σ.symm i)
  centered := fun t ht => by
    have := o.centered t ht
    rw [← this, ← Equiv.sum_comp σ]
    simp
  zeroMomentum := fun t ht => by
    have := o.zeroMomentum t ht
    rw [← this, ← Equiv.sum_comp σ]
    simp
  zeroAngular := fun t ht => by
    rw [angularMomentum_relabel]
    exact o.zeroAngular t ht
  negativeEnergy := fun t ht => by
    rw [energy_relabel]
    exact o.negativeEnergy t ht

@[simp] theorem Orbit.relabel_q (σ : Equiv.Perm Body) {m : Mass} (o : Orbit (m ∘ σ))
    (t : ℝ) : (o.relabel σ).q t = fun i => o.q t (σ.symm i) := rfl

@[simp] theorem Orbit.relabel_v (σ : Equiv.Perm Body) {m : Mass} (o : Orbit (m ∘ σ))
    (t : ℝ) : (o.relabel σ).v t = fun i => o.v t (σ.symm i) := rfl

@[simp] theorem Orbit.relabel_domain (σ : Equiv.Perm Body) {m : Mass} (o : Orbit (m ∘ σ)) :
    (o.relabel σ).domain = o.domain := rfl

theorem Orbit.realizes_relabel (σ : Equiv.Perm Body) {m : Mass} (o : Orbit (m ∘ σ))
    {n : ℕ} {w : Fin n → Body} (h : Realizes o w) : Realizes (o.relabel σ) (σ ∘ w) := by
  obtain ⟨s, hs, hA⟩ := area_perm σ.symm
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  obtain ⟨lo, hi, hlh, hsub, hlo, hhi, times, hmono, hin, hzero, hmid, hder⟩ := h
  refine ⟨lo, hi, hlh, hsub, ?_, ?_, times, hmono, hin, ?_, ?_, ?_⟩
  · simpa [hA, hs0] using hlo
  · simpa [hA, hs0] using hhi
  · intro t ht
    simp only [Orbit.relabel_q]
    rw [hA]
    simpa [hs0] using hzero t ht
  · intro i
    exact middle_relabel σ (hmid i)
  · intro i
    obtain ⟨d, hd, hd'⟩ := hder i
    refine ⟨s * d, mul_ne_zero hs0 hd, ?_⟩
    have : (fun t => area ((o.relabel σ).q t)) = fun t => s * area (o.q t) := by
      funext t
      exact hA _
    rw [this]
    exact hd'.const_mul s

theorem wordRealizable_relabel (σ : Equiv.Perm Body) {m : Mass} {n : ℕ} (w : Fin n → Body)
    (h : WordRealizable (m ∘ σ) w) : WordRealizable m (σ ∘ w) := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o.relabel σ, o.realizes_relabel σ ho⟩

theorem positiveMass_comp (σ : Equiv.Perm Body) {m : Mass} (hm : PositiveMass m) :
    PositiveMass (m ∘ σ) := fun i => hm (σ i)

theorem exists_perm_of_ne :
    ∀ i j : Body, i ≠ j → ∃ σ : Equiv.Perm Body, σ 0 = i ∧ σ 1 = j := by
  decide

theorem universal_two_of_cases
    (hsame : ∀ m : Mass, PositiveMass m → ∀ i : Body, WordRealizable m ![i, i])
    (h01 : ∀ m : Mass, PositiveMass m → WordRealizable m ![0, 1])
    (h10 : ∀ m : Mass, PositiveMass m → WordRealizable m ![1, 0]) :
    UniversalWords 2 := by
  intro m hm w
  by_cases hw : w 0 = w 1
  · have : w = ![w 0, w 0] := by
      funext k; fin_cases k <;> simp [hw]
    rw [this]
    exact hsame m hm _
  · obtain ⟨σ, h0, h1⟩ := exists_perm_of_ne _ _ hw
    have := wordRealizable_relabel σ ![0, 1] (h01 _ (positiveMass_comp σ hm))
    have hh : σ ∘ ![0, 1] = w := by
      funext k; fin_cases k <;> simp [h0, h1]
    rwa [hh] at this

end ACS4
