/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A401537 and A401989. One versus two twisted edges in a Klein bottle grid.
  We use the weighted Laplacian cofactor characterization from the entries.
  The grid has N = n+1 columns. All matrices are real.
-/
module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace KleinCrossing
noncomputable section
open Matrix Finset Filter
open scoped Kronecker BigOperators Topology

abbrev Sq (ι : Type) := Matrix ι ι ℝ

section Root
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_rank_one (u v : ι → ℝ) : (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]


end Root


section ChangeRoot
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unitAt (i : ι) : ι → ℝ := Pi.single i 1

@[simp] theorem unit_dot (i : ι) (x : ι → ℝ) : unitAt i ⬝ᵥ x = x i := by
  simp [unitAt, single_dotProduct]

@[simp] theorem dot_unit (i : ι) (x : ι → ℝ) : x ⬝ᵥ unitAt i = x i := by
  simp [unitAt, dotProduct_single]

theorem det_response (A : Sq ι) {x b : ι → ℝ} (hx : A *ᵥ x = b) (y : ℝ) :
    (A + y • vecMulVec b b).det = A.det * (1 + y * (b ⬝ᵥ x)) := by
  have he : A * (1 + vecMulVec (y • x) b) = A + y • vecMulVec b b := by
    rw [mul_add, mul_one, mul_vecMulVec, mulVec_smul, hx, smul_vecMulVec]
  rw [← he, det_mul, det_rank_one, dotProduct_smul, smul_eq_mul]

theorem at_root (L : Sq ι) (hr : L *ᵥ 1 = 0) (i : ι) :
    L.adjugate i i = (L + vecMulVec (unitAt i) (unitAt i)).det := by
  have hd := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hr (i := i) (by simp)
  have he : L + vecMulVec (unitAt i) (unitAt i) = L.updateRow i (L i + unitAt i) := by
    ext j k
    by_cases h : j = i
    · subst j; simp [vecMulVec_apply,unitAt]
    simp [vecMulVec_apply,unitAt,Pi.single_apply,h]
  rw [he, det_updateRow_add, updateRow_eq_self, hd, zero_add, adjugate_apply]
  rfl

theorem switch (L : Sq ι) (hl : (1 : ι → ℝ) ᵥ* L = 0)
    {u v : ι → ℝ} (hu : 1 ⬝ᵥ u = 1) (hv : 1 ⬝ᵥ v = 1) (w : ι → ℝ) :
    (L + vecMulVec u w).det = (L + vecMulVec v w).det := by
  let D := (1 : Sq ι) + vecMulVec (v-u) 1
  have hD : D.det = 1 := by rw [show D = _ from rfl, det_rank_one, dotProduct_sub, hv,hu]; ring
  have he : D * (L + vecMulVec u w) = L + vecMulVec v w := by
    unfold D
    rw [add_mul, one_mul, mul_add, vecMulVec_mul, hl, vecMulVec_zero, zero_add,
      vecMulVec_mul_vecMulVec, hu, one_smul, add_assoc,
      ← Matrix.add_vecMulVec]
    simp
  rw [← he, det_mul, hD, one_mul]

theorem mean_root (L : Sq ι) (hs : Lᵀ = L) (hr : L *ᵥ 1 = 0)
    {v : ι → ℝ} (hv : 1 ⬝ᵥ v = 1) (i : ι) :
    L.adjugate i i = (L + vecMulVec v v).det := by
  have he : 1 ⬝ᵥ unitAt i = 1 := dot_unit _ _
  have hl : (1 : ι → ℝ) ᵥ* L = 0 := by rw [← mulVec_transpose, hs, hr]
  rw [at_root L hr i, switch L hl he hv, ← det_transpose, transpose_add, hs,
    transpose_vecMulVec, switch L hl he hv]

end ChangeRoot
#print axioms mean_root


abbrev Col (n : ℕ) := Fin (n+1)

def grad (n : ℕ) : Matrix (Fin n) (Col n) ℝ :=
  of fun i => unitAt i.succ - unitAt i.castSucc

def path (n : ℕ) : Sq (Col n) := (grad n)ᵀ * grad n

def start (n : ℕ) : Col n → ℝ := unitAt 0
def finish (n : ℕ) : Col n → ℝ := unitAt (Fin.last n)

def pin (n : ℕ) := vecMulVec (start n) (start n)
def grounded (n : ℕ) := path n + (1/3 : ℝ) • pin n
def shifted (n : ℕ) := path n + (3 : ℝ) • (1 : Sq (Col n))

variable {n : ℕ}

theorem gradient (x : Col n → ℝ) (i : Fin n) :
    (grad n *ᵥ x) i = x i.succ - x i.castSucc := by
  change (unitAt i.succ - unitAt i.castSucc) ⬝ᵥ x = _
  rw [sub_dotProduct, unit_dot, unit_dot]

theorem path_symm (n : ℕ) : (path n)ᵀ = path n := by
  rw [path, transpose_mul, transpose_transpose]

theorem path_null (n : ℕ) : path n *ᵥ 1 = 0 := by
  have h : grad n *ᵥ 1 = 0 := by ext i; simp [gradient]
  rw [path, ← mulVec_mulVec,h,mulVec_zero]

theorem energy (x y : Col n → ℝ) :
    x ⬝ᵥ (path n *ᵥ y) = (grad n *ᵥ x) ⬝ᵥ (grad n *ᵥ y) := by
  rw [path, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem pin_eval (x : Col n → ℝ) : pin n *ᵥ x = x 0 • start n := by
  rw [pin,vecMulVec_mulVec]
  have : start n ⬝ᵥ x = x 0 := unit_dot _ _
  rw [this]
  ext i
  exact mul_comm _ _

theorem shift_pos (n : ℕ) : 0 < (shifted n).det := by
  apply PosDef.det_pos
  apply PosDef.of_dotProduct_mulVec_pos
  · change (shifted n)ᴴ = _
    simp [shifted,path]
  intro x hx
  have hx' := dotProduct_star_self_pos_iff.mpr hx
  have hg := dotProduct_star_self_nonneg (grad n *ᵥ x)
  simp only [star_trivial] at hx' hg ⊢
  rw [shifted,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,energy]
  linarith

theorem ground_pos (n : ℕ) : 0 < (grounded n).det := by
  apply PosDef.det_pos
  apply PosDef.of_dotProduct_mulVec_pos
  · change (grounded n)ᴴ = _
    simp [grounded,path,pin]
  intro x hx
  have hg := dotProduct_star_self_nonneg (grad n *ᵥ x)
  simp only [star_trivial] at hg ⊢
  rw [grounded,add_mulVec,smul_mulVec,pin_eval,dotProduct_add,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,energy, start,dot_unit]
  by_contra! h
  have h₀ : x 0 = 0 := by nlinarith
  have h₁ : grad n *ᵥ x = 0 := dotProduct_self_eq_zero.mp (by rw [h₀] at h; linarith)
  apply hx
  ext i
  induction i using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    have he := congrFun h₁ i
    rw [gradient, Pi.zero_apply] at he
    exact (sub_eq_zero.mp he).trans ih

#print axioms shift_pos
#print axioms ground_pos


/-- Discrete summation by parts. f is the flux entering a column. -/
theorem flux {x f : Col n → ℝ} (s : ℝ)
    (hd : ∀ i : Fin n, x i.succ - x i.castSucc = f i.succ)
    (hf : ∀ i : Fin n, f i.succ - f i.castSucc = s * x i.castSucc) :
    (path n + s • (1 : Sq (Col n))) *ᵥ x =
      (f (Fin.last n) + s * x (Fin.last n)) • finish n - f 0 • start n := by
  suffices aux : ∀ w : Col n → ℝ, w ⬝ᵥ ((path n + s • (1 : Sq (Col n))) *ᵥ x) =
      w ⬝ᵥ ((f (Fin.last n) + s * x (Fin.last n)) • finish n - f 0 • start n) by
    funext i
    simpa only [unit_dot] using aux (unitAt i)
  intro w
  rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,energy,dotProduct_smul,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,start,finish,dot_unit,dot_unit]
  simp only [smul_eq_mul, dotProduct, gradient, hd]
  rw [Fin.sum_univ_castSucc (fun i => w i * x i),mul_add,Finset.mul_sum,← add_assoc,
    ← Finset.sum_add_distrib]
  have he (i : Fin n) : (w i.succ - w i.castSucc) * f i.succ + s * (w i.castSucc * x i.castSucc)
      = w i.succ * f i.succ - w i.castSucc * f i.castSucc := by
    linear_combination -w i.castSucc * hf i
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have ht := (Fin.sum_univ_succ (fun i : Col n => w i * f i)).symm.trans
    (Fin.sum_univ_castSucc (fun i : Col n => w i * f i))
  linarith only [ht]

theorem constant_mode (n : ℕ) (y : ℝ) :
    (grounded n + y • vecMulVec (finish n - start n) (finish n - start n)).det =
      (grounded n).det * (1 + y * n) := by
  let x : Col n → ℝ := fun i => i.val
  have he : path n *ᵥ x = finish n - start n := by
    have e := flux (x := x) (f := fun _ => 1) 0 (by intro i; simp [x]) (by simp)
    simpa using e
  have hg : grounded n *ᵥ x = finish n - start n := by
    rw [grounded, add_mulVec,smul_mulVec,pin_eval,he]
    simp [x]
  rw [det_response _ hg,sub_dotProduct,finish,start,unit_dot,unit_dot]
  simp [x]

#print axioms flux
#print axioms constant_mode


def U : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | i+2 => 5*U (i+1) - U i

theorem recursion (i : ℕ) : U (i+2) = 5*U (i+1) - U i := by rw [U]

def H (i : ℕ) := U (i+1) - U i

theorem U_rise (i : ℕ) : 0 ≤ U i ∧ U i < U (i+1) := by
  induction i with
  | zero => norm_num [U]
  | succ i ih => rw [recursion i]; constructor <;> linarith

theorem U_pos (i : ℕ) : 0 < U (i+1) := (U_rise i).1.trans_lt (U_rise i).2

theorem H_step (i : ℕ) : H (i+1) - H i = 3 * U (i+1) := by
  rw [H,H,recursion i]
  ring

theorem cassini (i : ℕ) : H i ^ 2 - 1 = 3 * U i * U (i+1) := by
  induction i with
  | zero => norm_num [H,U]
  | succ i ih =>
    unfold H at *
    rw [recursion i]
    linear_combination ih

def forward (n : ℕ) : Col n → ℝ := fun i => H i.val
def backward (n : ℕ) : Col n → ℝ := fun i => H (n - i.val)

theorem drive_right (n : ℕ) :
    shifted n *ᵥ forward n = (3 * U (n+1)) • finish n := by
  have he := flux (x := forward n) (f := fun i => 3 * U i.val) 3
    (fun i => H_step i.val) (by intro i; simp [forward,H]; ring)
  have e : 3 * U n + 3 * H n = 3 * U (n+1) := by unfold H; ring
  simpa only [shifted,forward,Fin.val_last, Fin.val_zero, show U 0 = 0 by rfl, mul_zero, zero_smul, sub_zero, e] using he

theorem drive_left (n : ℕ) :
    shifted n *ᵥ backward n = (3 * U (n+1)) • start n := by
  have he := flux (x := backward n) (f := fun i => -(3 * U (n-i.val+1))) 3
    (by
      intro i
      let j := n - (i.val+1)
      change H j - H (n-i.val) = -(3 * U (j+1))
      rw [show n-i.val = j+1 by unfold j; omega]
      linarith [H_step j])
    (by
      intro i
      change -(3 * U (n-(i.val+1)+1)) - -(3 * U (n-i.val+1)) = 3 * H (n-i.val)
      rw [show n-(i.val+1)+1 = n-i.val by omega,H]
      ring)
  have e : -(3 * U (0+1)) + 3 * H 0 = 0 := by norm_num [H,U]
  simpa only [shifted,backward,Fin.val_last, Fin.val_zero,Nat.sub_self, Nat.sub_zero, e,
    zero_smul,zero_sub,neg_smul,neg_neg] using he

def loadVec (n : ℕ) (s : ℝ) := finish n - s • start n

theorem split_mode (n : ℕ) (s y : ℝ) (hs : s^2 = 1) :
    (shifted n + y • vecMulVec (loadVec n s) (loadVec n s)).det =
      (shifted n).det * (1 + y * (2*(H n-s)/(3*U (n+1)))) := by
  have hp := U_pos n
  let x := (3*U (n+1))⁻¹ • (forward n - s • backward n)
  have he : shifted n *ᵥ x = loadVec n s := by
    unfold x loadVec
    rw [mulVec_smul,mulVec_sub,mulVec_smul,drive_right,drive_left,
      smul_comm s,← smul_sub,inv_smul_smul₀ (by positivity)]
  have hz : H 0 = 1 := by norm_num [H,U]
  rw [det_response _ he]
  have hh : loadVec n s ⬝ᵥ x = 2*(H n-s)/(3*U (n+1)) := by
    rw [loadVec,sub_dotProduct,smul_dotProduct,smul_eq_mul,finish,start,unit_dot,unit_dot]
    simp only [x,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,backward,forward,
      Fin.val_last,Fin.val_zero,Nat.sub_self,Nat.sub_zero,hz]
    field_simp
    linear_combination H n * hs
  rw [hh]

#print axioms split_mode
#print axioms cassini


abbrev Row := Fin 3
abbrev Site (n : ℕ) := Col n × Row

def vertical : Sq Row := !![2,-1,-1; -1,2,-1; -1,-1,2]
def flipRows : Sq Row := !![0,0,1; 0,1,0; 1,0,0]
def ones : Sq Row := !![1,1,1; 1,1,1; 1,1,1]
def basis : Sq Row := !![1,1,1; 1,-2,0; 1,1,-1]
def freq : Row → ℝ := ![0,3,3]
def parity : Row → ℝ := ![1,1,-1]
def meanVal : Row → ℝ := ![3,0,0]

theorem basis_det : basis.det = 6 := by
  norm_num [basis, Matrix.det_fin_three]

theorem diag_vertical : vertical * basis = basis * diagonal freq := by
  rw [diagonal_fin_three,vertical,basis,Matrix.mul_fin_three,Matrix.mul_fin_three]
  norm_num [freq]

theorem diag_flip : flipRows * basis = basis * diagonal parity := by
  rw [diagonal_fin_three,flipRows,basis,Matrix.mul_fin_three,Matrix.mul_fin_three]
  norm_num [parity]

theorem diag_ones : ones * basis = basis * diagonal meanVal := by
  rw [diagonal_fin_three,ones,basis,Matrix.mul_fin_three,Matrix.mul_fin_three]
  norm_num [meanVal]

theorem transp_vertical : verticalᵀ = vertical := by
  rw [Matrix.eta_fin_three verticalᵀ]
  rfl

theorem transp_flip : flipRowsᵀ = flipRows := by
  rw [Matrix.eta_fin_three flipRowsᵀ]
  rfl

theorem ones_apply (i j : Row) : ones i j = 1 := by
  have h : ones = (of fun _ _ => (1:ℝ) : Sq Row) := by
    rw [Matrix.eta_fin_three (of fun _ _ => (1:ℝ) : Sq Row)]
    rfl
  rw [h]
  rfl

theorem vertical_null : vertical *ᵥ 1 = 0 := by
  have he : vertical * ones = 0 := by
    rw [vertical,ones,Matrix.mul_fin_three,Matrix.eta_fin_three (0 : Sq Row)]
    norm_num
  ext i
  simpa [Matrix.mul_apply,ones_apply,mulVec,dotProduct] using congrArg (fun M => M i 0) he

theorem flip_null : flipRows *ᵥ 1 = 1 := by
  have he : flipRows * ones = ones := by
    rw [flipRows,ones,Matrix.mul_fin_three]
    norm_num
  ext i
  simpa [Matrix.mul_apply,ones_apply,mulVec,dotProduct] using congrArg (fun M => M i 0) he

def ends (n : ℕ) := pin n + vecMulVec (finish n) (finish n)
def bridge (n : ℕ) := vecMulVec (start n) (finish n) + vecMulVec (finish n) (start n)

/-- Each internal path edge and vertical triangle edge has weight one.
The three end-to-end edges are twisted by row reversal and have weight y. -/
def lap (n : ℕ) (y : ℝ) : Sq (Site n) :=
  path n ⊗ₖ (1 : Sq Row) + (1 : Sq (Col n)) ⊗ₖ vertical +
    y • (ends n ⊗ₖ (1 : Sq Row) - bridge n ⊗ₖ flipRows)

def cofactor (n : ℕ) (y : ℝ) : ℝ := (lap n y).adjugate (0,0) (0,0)



theorem kron_null {ι : Type} [Fintype ι] (A : Sq ι) (B : Sq Row) (i : ι) (j : Row) :
    ((A ⊗ₖ B) *ᵥ (1 : ι × Row → ℝ)) (i,j) = (A *ᵥ 1) i * (B *ᵥ 1) j := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ends_null (n : ℕ) : ends n *ᵥ 1 = bridge n *ᵥ 1 := by
  simp [ends, bridge, add_mulVec,pin,start,finish,vecMulVec_mulVec]

theorem lap_null (n : ℕ) (y : ℝ) : lap n y *ᵥ 1 = 0 := by
  ext ⟨i,j⟩
  simp only [lap,add_mulVec,smul_mulVec,sub_mulVec, Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    kron_null,path_null,vertical_null,flip_null, ends_null,one_mulVec]
  simp

theorem lap_symm (n : ℕ) (y : ℝ) : (lap n y)ᵀ = lap n y := by
  have he : (ends n)ᵀ = ends n := by simp [ends,pin,transpose_vecMulVec]
  have hb : (bridge n)ᵀ = bridge n := by simp [bridge,transpose_vecMulVec,add_comm]
  simp only [lap, transpose_add, transpose_smul,transpose_sub, ← kroneckerMap_transpose,
    transpose_one, transp_vertical,transp_flip,path_symm,he,hb]

#print axioms lap_null
#print axioms lap_symm


/-- Put mass 1/3 on each vertex of the initial column. -/
def seed (n : ℕ) : Site n → ℝ := fun z => start n z.1 / 3

theorem seed_sum (n : ℕ) : 1 ⬝ᵥ seed n = 1 := by
  simp [dotProduct,seed,Fintype.sum_prod_type,Fin.sum_univ_three,
    start,unitAt,Pi.single_apply, ite_div, Finset.sum_add_distrib]
  norm_num

def pinned (n : ℕ) (y : ℝ) := lap n y + (1/9 : ℝ) • (pin n ⊗ₖ ones)

theorem rooted (n : ℕ) (y : ℝ) : cofactor n y = (pinned n y).det := by
  have h : vecMulVec (seed n) (seed n) = (1/9 : ℝ) • (pin n ⊗ₖ ones) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [vecMulVec_apply,Matrix.smul_apply, kronecker_apply,ones_apply,pin,vecMulVec_apply]
    simp only [seed,smul_eq_mul]
    ring
  rw [cofactor,mean_root _ (lap_symm _ _) (lap_null _ _) (seed_sum n),h]
  rfl

def change (n : ℕ) := (1 : Sq (Col n)) ⊗ₖ basis

def modes (n : ℕ) (y : ℝ) :=
  path n ⊗ₖ (1 : Sq Row) + (1 : Sq (Col n)) ⊗ₖ diagonal freq +
    y • (ends n ⊗ₖ (1 : Sq Row) - bridge n ⊗ₖ diagonal parity) +
    (1/9 : ℝ) • (pin n ⊗ₖ diagonal meanVal)

theorem diagonalize (n : ℕ) (y : ℝ) :
    pinned n y * change n = change n * modes n y := by
  simp only [pinned,lap,modes,change,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,← mul_kronecker_mul,mul_one,one_mul,diag_vertical,diag_flip,diag_ones]

def block (n : ℕ) (y : ℝ) (j : Row) : Sq (Col n) :=
  path n + freq j • (1 : Sq (Col n)) + y • (ends n - parity j • bridge n) +
    (1/9 : ℝ) • (meanVal j • pin n)

theorem block_form (n : ℕ) (y : ℝ) : modes n y = blockDiagonal (block n y) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hij : i = j
  · subst j
    simp [modes,block,blockDiagonal_apply]
    ring
  simp [modes,blockDiagonal_apply,Matrix.one_apply,hij]

theorem product_form (n : ℕ) (y : ℝ) :
    cofactor n y = ∏ i : Row, (block n y i).det := by
  have hd : (change n).det ≠ 0 := by
    rw [change,det_kronecker,basis_det,det_one,one_pow,one_mul]
    positivity
  have h := congrArg Matrix.det (diagonalize n y)
  rw [det_mul,det_mul,block_form,det_blockDiagonal,mul_comm (change n).det] at h
  rw [rooted]
  exact mul_right_cancel₀ hd h

#print axioms product_form


theorem mode_zero (n : ℕ) (y : ℝ) :
    block n y 0 = grounded n + y • vecMulVec (finish n - start n) (finish n - start n) := by
  ext i j
  simp [block, freq, parity, meanVal, grounded, ends, pin, bridge, vecMulVec_apply]
  ring

theorem mode_even (n : ℕ) (y : ℝ) :
    block n y 1 = shifted n + y • vecMulVec (loadVec n 1) (loadVec n 1) := by
  ext i j
  simp [block,freq,parity,meanVal,shifted,ends,pin,bridge,loadVec,vecMulVec_apply]
  left
  ring

theorem mode_odd (n : ℕ) (y : ℝ) :
    block n y 2 = shifted n + y • vecMulVec (loadVec n (-1)) (loadVec n (-1)) := by
  ext i j
  simp [block,freq,parity,meanVal,shifted,ends,pin,bridge,loadVec,vecMulVec_apply]
  left
  ring

def base (n : ℕ) : ℝ := (grounded n).det * (shifted n).det ^ 2

theorem base_pos (n : ℕ) : 0 < base n := mul_pos (ground_pos n) (pow_pos (shift_pos n) _)

theorem factor (n : ℕ) (y : ℝ) :
    cofactor n y = base n * (1 + n*y) * (1 + y * (2*(H n-1)/(3*U (n+1)))) *
      (1 + y * (2*(H n+1)/(3*U (n+1)))) := by
  rw [product_form, Fin.prod_univ_three,mode_zero,mode_even,mode_odd,
    constant_mode,split_mode n 1 y (by norm_num),split_mode n (-1) y (by norm_num)]
  unfold base
  ring

def q (n : ℕ) := U n / U (n+1)
def singleRatio (n : ℕ) : ℝ := (n+1 : ℝ) + (1 - 4*q n)/3
def doubleRatio (n : ℕ) : ℝ := (4/3) * (n*(1-q n)+q n)
def tripleRatio (n : ℕ) : ℝ := (4/3) * n * q n

theorem expand (n : ℕ) (y : ℝ) :
    cofactor n y =
      base n * (1 + singleRatio n * y + doubleRatio n * y^2 + tripleRatio n * y^3) := by
  have hp := U_pos n
  have he : 2*(H n-1)/(3*U (n+1)) * (2*(H n+1)/(3*U (n+1))) = (4/3)*q n := by
    rw [q]
    field_simp
    linear_combination 4 * cassini n
  have ha : 2*(H n-1)/(3*U (n+1)) + 2*(H n+1)/(3*U (n+1)) = (4/3)*(1-q n) := by
    rw [q,H]
    field_simp
    ring
  rw [factor, singleRatio, doubleRatio, tripleRatio]
  linear_combination base n * (1 + n*y) * y^2 * he + base n * (1 + n*y) * y * ha

#print axioms factor
#print axioms expand


open Polynomial in
def tree (n : ℕ) : Polynomial ℝ :=
  C (base n) + C (base n * singleRatio n) * X +
    C (base n * doubleRatio n) * X^2 + C (base n * tripleRatio n) * X^3

theorem realizes (n : ℕ) (y : ℝ) : (tree n).eval y = cofactor n y := by
  rw [expand]
  simp only [tree, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X]
  ring

theorem unique_tree {p : Polynomial ℝ} (h : ∀ y, p.eval y = cofactor n y) : p = tree n :=
  Polynomial.funext fun y => (h y).trans (realizes n y).symm

def count (n j : ℕ) : ℝ := (tree n).coeff j

theorem count_zero (n : ℕ) : count n 0 = base n := by
  simp only [count,tree,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
  norm_num

theorem count_one (n : ℕ) : count n 1 = base n * singleRatio n := by
  simp only [count,tree,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
  norm_num

theorem count_two (n : ℕ) : count n 2 = base n * doubleRatio n := by
  simp only [count,tree,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X]
  norm_num

theorem q_step (n : ℕ) : q (n+1) = 1/(5-q n) := by
  have h := U_pos n
  rw [q,q,recursion]
  rw [← mul_div_mul_right (1:ℝ) _ h.ne']
  rw [one_mul,sub_mul,div_mul_cancel₀ _ h.ne']

theorem q_zero : q 0 = 0 := by norm_num [q,U]

theorem q_small (n : ℕ) : q n < 1/4 := by
  induction n with
  | zero => rw [q_zero]; norm_num
  | succ n ih =>
    rw [q_step, div_lt_iff₀ (by linarith : 0 < 5-q n)]
    linarith

theorem q_upper (n : ℕ) : q n < 4/19 := by
  cases n with
  | zero => rw [q_zero]; norm_num
  | succ i =>
    have h := q_small i
    rw [q_step,div_lt_iff₀ (by linarith : 0 < 5-q i)]
    linarith

theorem q_inc : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => rw [q_step 0,q_zero]; norm_num
  | succ n ih =>
    have h := q_small (n+1)
    conv_lhs => rw [q_step n]
    conv_rhs => rw [q_step (n+1)]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem gap (n : ℕ) :
    singleRatio n - doubleRatio n = (2 - (n-2:ℝ) * (1-4*q n))/3 := by
  rw [singleRatio,doubleRatio]
  ring

#print axioms unique_tree
#print axioms gap


theorem before (hn : n+1 ≤ 15) : count n 2 < count n 1 := by
  rw [count_one,count_two,mul_lt_mul_iff_right₀ (base_pos n), ← sub_pos,gap]
  have ht : (n:ℝ) ≤ 14 := by exact_mod_cast (by omega : n ≤ 14)
  have hu := q_small n
  by_cases h : n ≤ 2
  · have h' : (n:ℝ) ≤ 2 := by exact_mod_cast h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
      (by linarith : 0 ≤ 1-4*q n)]
  have hl : (2:ℝ) < n := by exact_mod_cast (lt_of_not_ge h)
  have hx := q_inc (lt_of_not_ge h)
  have hq : q 2 = 5/24 := by
    rw [q_step 1,q_step 0,q_zero]
    norm_num
  nlinarith [mul_lt_mul_of_pos_left (show 1-4*q n < 1/6 by linarith)
    (show 0 < (n:ℝ)-2 by linarith)]

theorem after (hn : 16 ≤ n+1) : count n 1 < count n 2 := by
  rw [count_one,count_two,mul_lt_mul_iff_right₀ (base_pos n), ← sub_neg,gap]
  have ht : (15:ℝ) ≤ n := by exact_mod_cast (by omega : 15 ≤ n)
  have h := q_upper n
  nlinarith [mul_lt_mul_of_pos_left (show (3:ℝ)/19 < 1-4*q n by linarith)
    (show 0 < (n:ℝ)-2 by linarith)]

theorem crossing (n : ℕ) : (count n 1 > count n 2 ↔ n+1 ≤ 15) ∧
    (count n 1 < count n 2 ↔ 16 ≤ n+1) := by
  exact ⟨⟨fun h => le_of_not_gt (fun e => (after e).not_ge h.le),before⟩,
    ⟨fun h => le_of_not_gt (fun e => (before (by omega)).not_ge h.le),after⟩⟩

theorem q_limit : Tendsto q atTop (𝓝 ((5 - Real.sqrt 21)/2)) := by
  let L := ⨆ i, q i
  have hu : L ≤ 1/4 := ciSup_le fun i => (q_small i).le
  have hd : 0 < 5-L := by linarith
  have ht : Tendsto q atTop (𝓝 L) :=
    tendsto_atTop_ciSup q_inc.monotone ⟨1/4, by rintro _ ⟨i,rfl⟩; exact (q_small i).le⟩
  have h₁ : Tendsto (fun i => q (i+1)) atTop (𝓝 L) := ht.comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun i => q (i+1)) atTop (𝓝 (1/(5-L))) := by
    simp_rw [q_step]
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub ht) hd.ne'
  have he := (eq_div_iff hd.ne').mp (tendsto_nhds_unique h₁ h₂)
  have hs : (5 - 2*L)^2 = 21 := by nlinarith
  have hsq : Real.sqrt 21 = 5 - 2*L := by
    rw [← hs,Real.sqrt_sq (by linarith : 0 ≤ 5 - 2*L)]
  rwa [show (5 - Real.sqrt 21)/2 = L by linarith]

theorem difference (n : ℕ) :
    count n 1 / count n 0 - ((n:ℝ)+1) = (1 - 4*q n)/3 := by
  rw [count_one,count_zero,mul_div_cancel_left₀ _ (base_pos n).ne',singleRatio]
  ring

theorem offset_limit : Tendsto (fun n => count n 1 / count n 0 - ((n:ℝ)+1))
    atTop (𝓝 ((2 * Real.sqrt 21 - 9)/3)) := by
  simp_rw [difference]
  convert ((q_limit.const_mul 4).const_sub 1).div_const 3 using 2
  ring

theorem positive_offset : 0 < (2 * Real.sqrt 21 - 9)/3 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num),Real.sqrt_nonneg (21:ℝ)]

theorem relative_limit : Tendsto (fun n => (count n 1 / count n 0) / ((n:ℝ)+1))
    atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (show (n:ℝ) ≤ (n:ℝ) + 1 by linarith))
      tendsto_natCast_atTop_atTop
  have ht := (offset_limit.div_atTop h).const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [sub_div,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  ring

#print axioms crossing
#print axioms offset_limit
#print axioms positive_offset
#print axioms relative_limit


/-- Coefficients indexed by the number of columns, as in the OEIS entries. -/
def c : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => count n

theorem from_cofactor {N : ℕ} (hN : 0 < N) {p : Polynomial ℝ}
    (hp : ∀ y, p.eval y = cofactor (N-1) y) (j : ℕ) :
    p.coeff j = c N j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [unique_tree hp]
  rfl

theorem A401537_crossing {N : ℕ} (hN : 0 < N) :
    (c N 1 > c N 2 ↔ N ≤ 15) ∧ (c N 1 < c N 2 ↔ 16 ≤ N) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact crossing n

theorem A401537_difference : Tendsto (fun N => c N 1 / c N 0 - (N:ℝ))
    atTop (𝓝 ((2*Real.sqrt 21-9)/3)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [c, Nat.cast_add, Nat.cast_one] using offset_limit

theorem A401537_relative : Tendsto (fun N => c N 1 / c N 0 / (N:ℝ)) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [c, Nat.cast_add, Nat.cast_one] using relative_limit

#print axioms from_cofactor
#print axioms A401537_crossing
#print axioms A401537_difference
#print axioms A401537_relative

end
end KleinCrossing
end
