import ACS4.Model
import ACS4.Energy
import ACS4.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ShortDefs: definitions for the proof of Theorem 1.1

All definitions, structures (`Traj`, `BB`, `Window`) and trivial transfer lemmas used by the
`ACS4/Short*.lean` modules: the relative-coordinate forms of (2), (4), (5), (7), Lemma 3.8(d)
and (9) of the paper.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

abbrev HS := ℂ × ℂ × ℂ × ℂ          -- (u_A, u̇_A, u_C, u̇_C), u_i = q_i - q_B

def K (w : ℂ) : ℂ := ((‖w‖ ^ 3)⁻¹ : ℝ) • w          -- K(z) = z/|z|³
def cr (z w : ℂ) : ℝ := (star z * w).im             -- z × w
def dt (z w : ℂ) : ℝ := (star z * w).re             -- z · w

/-- (2): ü_A = -(1+x)K(u_A) + y(K(u_C-u_A) - K(u_C)), symmetric for C. -/
def field (x y : ℝ) (s : HS) : HS :=
  (s.2.1, -(1 + x) • K s.1 + y • (K (s.2.2.1 - s.1) - K s.2.2.1),
   s.2.2.2, -(1 + y) • K s.2.2.1 + x • (K (s.1 - s.2.2.1) - K s.1))

def Free (s : HS) : Prop := s.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ s.2.2.1 ≠ s.1
/-- zero angular momentum, (4) with J = 0: x u×u̇ + y U×U̇ + xy (U-u)×(U̇-u̇) = 0 -/
def ZAM (x y : ℝ) (s : HS) : Prop :=
  x * cr s.1 s.2.1 + y * cr s.2.2.1 s.2.2.2 + x * y * cr (s.2.2.1 - s.1) (s.2.2.2 - s.2.1) = 0
/-- (5) -/
def EnergyBd (x y : ℝ) (s : HS) : Prop :=
  x * ‖s.2.1‖ ^ 2 + y * ‖s.2.2.2‖ ^ 2 ≤
    2 * (1 + x + y) * (x / ‖s.1‖ + y / ‖s.2.2.1‖ + x * y / ‖s.2.2.1 - s.1‖)

structure Traj (x y : ℝ) (I : Set ℝ) (ζ : ℝ → HS) : Prop where
  isOpen : IsOpen I
  deriv : ∀ t ∈ I, HasDerivAt ζ (field x y (ζ t)) t
  free : ∀ t ∈ I, Free (ζ t)
  zam : ∀ t ∈ I, ZAM x y (ζ t)
  energy : ∀ t ∈ I, EnergyBd x y (ζ t)

/-- Label views. `false` = A, `true` = C (exchange outer labels and conjugate). -/
def view : Bool → HS → HS
  | false, s => s
  | true, s => (star s.2.2.1, star s.2.2.2, star s.1, star s.2.1)
def mI (x y : ℝ) : Bool → ℝ
  | false => x
  | true => y
def mJ (x y : ℝ) (i : Bool) : ℝ := mI x y (!i)

-- per-label quantities: written ONLY through `view i s`, `mI x y i`, `mJ x y i`
def r (i : Bool) (s : HS) : ℝ := ‖(view i s).1‖
def rdot (i : Bool) (s : HS) : ℝ := dt (view i s).1 (view i s).2.1 / r i s
def h (i : Bool) (s : HS) : ℝ := -cr (view i s).1 (view i s).2.1        -- h_A = -u_A×u̇_A, h_C = u_C×u̇_C
def phi (s : HS) : ℝ := Complex.arg (-(star s.1 * s.2.2.1))             -- φ
def alpha (mi : ℝ) : ℝ := mi / (1 + mi)
def Yj (mi : ℝ) (s : HS) : ℂ := s.2.2.1 - (alpha mi : ℂ) * s.1         -- Y_i in the view
def theta (x y : ℝ) (i : Bool) (s : HS) : ℝ :=
  Complex.arg (-(star (view i s).1) * Yj (mI x y i) (view i s))         -- θ_i = arg(e^{iφ}+α_i r_i/r_j)
def Fz (mi z : ℝ) : ℝ := z + Real.arcsin (alpha mi * Real.sin z)        -- F_i
def Fd (mi z : ℝ) : ℝ := 1 + alpha mi * Real.cos z / Real.sqrt (1 - (alpha mi * Real.sin z) ^ 2)
def Bf (x y : ℝ) (i : Bool) (s : HS) : ℝ :=
  1 + mI x y i * (1 + Real.cos (Fz (mI x y i) (theta x y i s)))        -- γ_i
def P (x y : ℝ) (i : Bool) (s : HS) : ℝ :=
  (mI x y i + mJ x y i) * h i s / (mJ x y i * Bf x y i s)
def Theta (x y : ℝ) (s : HS) : ℝ := max (Fz x (theta x y false s)) (Fz y (theta x y true s))
def dmin (s : HS) : ℝ := min ‖s.1‖ ‖s.2.2.1‖
def Dmax (s : HS) : ℝ := max ‖s.1‖ ‖s.2.2.1‖
def fpert (x y : ℝ) (i : Bool) (s : HS) : ℂ :=                          -- f_i
  mJ x y i • (K ((view i s).2.2.1 - (view i s).1) - K (view i s).2.2.1)
def rddot (x y : ℝ) (i : Bool) (s : HS) : ℝ :=                          -- r̈_i, Lemma 3.8(d)
  h i s ^ 2 / r i s ^ 3 - (1 + mI x y i) / r i s ^ 2 + dt (view i s).1 (fpert x y i s) / r i s
def hdot (x y : ℝ) (i : Bool) (s : HS) : ℝ :=                           -- ḣ_i, (7)
  -mJ x y i * cr (view i s).1 (view i s).2.2.1 *
    (1 / ‖(view i s).2.2.1 - (view i s).1‖ ^ 3 - 1 / ‖(view i s).2.2.1‖ ^ 3)
def thetaRate (x y : ℝ) (i : Bool) (s : HS) : ℝ :=                      -- χ_i, (7)
  1 / r i s ^ 2 + mI x y i * (1 + mI x y i + mJ x y i) /
    (mJ x y i * (1 + mI x y i) ^ 2 * ‖Yj (mI x y i) (view i s)‖ ^ 2)
def Pdot (x y : ℝ) (i : Bool) (s : HS) : ℝ :=
  (mI x y i + mJ x y i) / mJ x y i * (hdot x y i s / Bf x y i s +
    h i s * mI x y i * Real.sin (Fz (mI x y i) (theta x y i s)) *
      Fd (mI x y i) (theta x y i s) * (thetaRate x y i s * h i s) / Bf x y i s ^ 2)

/-- inside a closed BB interval: B on the far side or strictly off the line -/
def Good (s : HS) : Prop := cr s.1 s.2.2.1 ≤ 0 ∧ (cr s.1 s.2.2.1 = 0 → dt s.1 s.2.2.1 < 0)

-- symmetries of states
def conjS (s : HS) : HS := (star s.1, star s.2.1, star s.2.2.1, star s.2.2.2)
def revS (s : HS) : HS := (s.1, -s.2.1, s.2.2.1, -s.2.2.2)
def sclS (lam : ℝ) (s : HS) : HS :=
  (lam • s.1, (Real.sqrt lam)⁻¹ • s.2.1, lam • s.2.2.1, (Real.sqrt lam)⁻¹ • s.2.2.2)

-- abstract two-label machinery (used with ρ := rads ζ, ρ' := rdots ζ)
def Act (ρ : Bool → ℝ → ℝ) (i : Bool) (t : ℝ) : Prop := ρ i t ≤ ρ (!i) t
def Out (ρ ρ' : Bool → ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=      -- nearest just after t
  ρ i t < ρ (!i) t ∨ (ρ i t = ρ (!i) t ∧ ρ' i t ≤ ρ' (!i) t)
def Inc (ρ ρ' : Bool → ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=      -- nearest just before t
  ρ i t < ρ (!i) t ∨ (ρ i t = ρ (!i) t ∧ ρ' (!i) t ≤ ρ' i t)
def dminF (ρ : Bool → ℝ → ℝ) (t : ℝ) : ℝ := min (ρ false t) (ρ true t)
def rads (ζ : ℝ → HS) : Bool → ℝ → ℝ := fun i t => r i (ζ t)
def rdots (ζ : ℝ → HS) : Bool → ℝ → ℝ := fun i t => rdot i (ζ t)
def Sclock (ρ : Bool → ℝ → ℝ) (a t : ℝ) : ℝ := ∫ τ in a..t, 1 / dminF ρ τ ^ 2   -- S
def Lclock (ρ : Bool → ℝ → ℝ) (a t : ℝ) : ℝ := ∫ τ in a..t, 1 / dminF ρ τ       -- ∫dt/d
def Eint (x y : ℝ) (i : Bool) (ζ : ℝ → HS) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, ‖fpert x y i (ζ τ)‖
def Zsq (x y : ℝ) (i : Bool) (s : HS) : ℝ :=
  ‖(view i s).2.1‖ ^ 2 + 2 * (1 + mI x y i) * (1 - 1 / r i s)        -- Z²

/-- A BB interval [0,b], reflected so that u_A × u_C < 0 inside. -/
structure BB (x y : ℝ) (I : Set ℝ) (ζ : ℝ → HS) (b : ℝ) : Prop where
  traj : Traj x y I ζ
  pos : 0 < b
  sub : Icc 0 b ⊆ I
  inside : ∀ t ∈ Ioo 0 b, cr (ζ t).1 (ζ t).2.2.1 < 0
  syz0 : cr (ζ 0).1 (ζ 0).2.2.1 = 0 ∧ dt (ζ 0).1 (ζ 0).2.2.1 < 0
  syzb : cr (ζ b).1 (ζ b).2.2.1 = 0 ∧ dt (ζ b).1 (ζ b).2.2.1 < 0
  trans0 : cr (ζ 0).2.1 (ζ 0).2.2.1 + cr (ζ 0).1 (ζ 0).2.2.2 ≠ 0     -- transversal syzygy
  transb : cr (ζ b).2.1 (ζ b).2.2.1 + cr (ζ b).1 (ζ b).2.2.2 ≠ 0

/-- (9), with peak ≥ 16: d(0)=1, ḋ(0+)=0, d ≥ 1, peak ≥ 16, P(L-) ≤ 1/2. -/
structure Window (x y : ℝ) (I : Set ℝ) (ζ : ℝ → HS) (L : ℝ) : Prop where
  traj : Traj x y I ζ
  L_pos : 0 < L
  sub : Icc 0 L ⊆ I
  good : ∀ t ∈ Icc 0 L, Good (ζ t)
  angle : ∀ t ∈ Icc 0 L, Theta x y (ζ t) ≤ 2 * Real.pi / 3
  d0 : dmin (ζ 0) = 1
  out0 : ∀ i, Out (rads ζ) (rdots ζ) i 0 → rdot i (ζ 0) = 0
  dge : ∀ t ∈ Icc 0 L, 1 ≤ dmin (ζ t)
  peak : ∃ t ∈ Icc 0 L, 16 ≤ dmin (ζ t)
  Ppos : ∀ t ∈ Ico 0 L, ∀ i, Act (rads ζ) i t → 0 < P x y i (ζ t)
  PL : ∀ i, Inc (rads ζ) (rdots ζ) i L → P x y i (ζ L) ≤ 1 / 2

def relS {m : Mass} (o : Orbit m) (t : ℝ) : HS :=
  (o.q t 0 - o.q t 1, o.v t 0 - o.v t 1, o.q t 2 - o.q t 1, o.v t 2 - o.v t 1)

/-! ## Trivial simp / transfer lemmas -/

section Simp
variable {x y : ℝ} {s : HS}

@[simp] theorem view_false (s : HS) : view false s = s := rfl
@[simp] theorem view_true (s : HS) : view true s = (star s.2.2.1, star s.2.2.2, star s.1, star s.2.1) := rfl
@[simp] theorem view_view (s : HS) : view true (view true s) = s := by
  simp [view]
@[simp] theorem mI_false (x y : ℝ) : mI x y false = x := rfl
@[simp] theorem mI_true (x y : ℝ) : mI x y true = y := rfl
@[simp] theorem mJ_false (x y : ℝ) : mJ x y false = y := rfl
@[simp] theorem mJ_true (x y : ℝ) : mJ x y true = x := rfl

@[simp] theorem r_false (s : HS) : r false s = ‖s.1‖ := rfl
@[simp] theorem r_true (s : HS) : r true s = ‖s.2.2.1‖ := by simp [r, view]

theorem r_swap (s : HS) : r true s = r false (view true s) := by simp [r, view]
theorem rdot_swap (s : HS) : rdot true s = rdot false (view true s) := by
  simp only [rdot, r_swap s]; rfl
theorem h_swap (s : HS) : h true s = h false (view true s) := rfl
theorem theta_swap (x y : ℝ) (s : HS) : theta x y true s = theta y x false (view true s) := rfl
theorem Fz_theta_swap (x y : ℝ) (s : HS) :
    Fz (mI x y true) (theta x y true s) = Fz (mI y x false) (theta y x false (view true s)) := rfl
theorem Bf_swap (x y : ℝ) (s : HS) : Bf x y true s = Bf y x false (view true s) := rfl
theorem P_swap (x y : ℝ) (s : HS) : P x y true s = P y x false (view true s) := rfl
theorem Pdot_swap (x y : ℝ) (s : HS) : Pdot x y true s = Pdot y x false (view true s) := rfl
theorem rddot_swap (x y : ℝ) (s : HS) : rddot x y true s = rddot y x false (view true s) := by
  simp only [rddot, r_swap s]; rfl
theorem hdot_swap (x y : ℝ) (s : HS) : hdot x y true s = hdot y x false (view true s) := rfl
theorem thetaRate_swap (x y : ℝ) (s : HS) :
    thetaRate x y true s = thetaRate y x false (view true s) := by
  simp only [thetaRate, r_swap s]; rfl
theorem fpert_swap (x y : ℝ) (s : HS) : fpert x y true s = fpert y x false (view true s) := rfl
theorem Zsq_swap (x y : ℝ) (s : HS) : Zsq x y true s = Zsq y x false (view true s) := by
  simp only [Zsq, r_swap s]; rfl

theorem phi_view (s : HS) : phi (view true s) = phi s := by
  simp only [phi, view, star_star]; congr 1; ring

theorem cr_view (i : Bool) (s : HS) : cr (view i s).1 (view i s).2.2.1 = cr s.1 s.2.2.1 := by
  cases i
  · rfl
  · simp only [cr, view, star_star]
    rw [mul_comm]

theorem dt_view (i : Bool) (s : HS) : dt (view i s).1 (view i s).2.2.1 = dt s.1 s.2.2.1 := by
  cases i
  · rfl
  · simp only [dt, view, star_star]
    rw [mul_comm]

theorem Free_view (s : HS) : Free (view true s) ↔ Free s := by
  simp only [Free, view, star_eq_zero, ne_eq, star_inj]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun e => h3 e.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun e => h3 e.symm⟩

theorem Good_view (s : HS) : Good (view true s) ↔ Good s := by
  simp only [Good, cr_view true s, dt_view true s]

theorem dminF_rads (ζ : ℝ → HS) (t : ℝ) : dminF (rads ζ) t = dmin (ζ t) := by
  simp [dminF, rads, dmin, r]

theorem dmin_swap (s : HS) : dmin (view true s) = dmin s := by
  simp [dmin, view, min_comm]

theorem Dmax_swap (s : HS) : Dmax (view true s) = Dmax s := by
  simp [Dmax, view, max_comm]

theorem theta_swap_swap (x y : ℝ) (s : HS) : theta y x true (view true s) = theta x y false s := by
  simp only [theta, view_view]; rfl

theorem Theta_swap (x y : ℝ) (s : HS) : Theta y x (view true s) = Theta x y s := by
  unfold Theta
  rw [max_comm, theta_swap_swap]; rfl

end Simp

end ACS4.Short
