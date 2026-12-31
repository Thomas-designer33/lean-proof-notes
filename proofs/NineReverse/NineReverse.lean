/-
  Project initiated and published by James Junhao Zhang.
  Proof development and Lean 4 formalization by OpenAI Codex.

  A264979 and A265338. Classify the positive moduli whose multiples
  are preserved by base-nine reversal with trailing zeros restored.
  A264995 follows from a general criterion for preserving residues.
-/
module
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace NineReverse
open Nat

def rev (b n : ℕ) : ℕ :=
  if n=0 then 0 else if 1<b ∧ b ∣ n then b*rev b (n/b)
  else ofDigits b (digits b n).reverse
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by tauto)

@[simp] theorem zero (b : ℕ) : rev b 0=0 := by rw [rev];simp

theorem trailing {b : ℕ} (hb : 1<b) (n : ℕ) : rev b (b*n)=b*rev b n := by
  by_cases z : n=0
  · simp [z]
  have h : b*n≠0 := Nat.mul_ne_zero (by omega) z
  rw [rev,ite_eq_right h,ite_eq_left ⟨hb,dvd_mul_right _ _⟩,Nat.mul_div_cancel_left _ (by omega)]

lemma plain {b n : ℕ} (h : ¬ b∣n) : rev b n=ofDigits b (digits b n).reverse := by
  have p : n≠0 := by intro e;rw [e] at h;exact h (dvd_zero _)
  rw [rev,ite_eq_right p,ite_eq_right (fun t => h t.2)]

lemma encoded {b d : ℕ} {L : List ℕ} (hb : 1<b) (p : 0<d) (q : d<b)
    (u : ∀ j ∈ L, j<b) (last : ∀ h : d::L≠[], (d::L).getLast h ≠ 0) :
    rev b (ofDigits b (d::L))=ofDigits b (d::L).reverse := by
  have x : ¬b∣ofDigits b (d::L) := by
    rw [ofDigits_cons,Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]
    omega
  rw [plain x,digits_ofDigits b hb _ (by simpa using And.intro q u) last]

theorem residueWord {b m : ℕ} (h : b ≡ 1 [MOD m]) (L : List ℕ) :
    ofDigits b L.reverse ≡ ofDigits b L [MOD m] := by
  induction L with
  | nil => exact ModEq.refl _
  | cons d L ih =>
    rw [ofDigits_reverse_cons,ofDigits_cons,add_comm d]
    have x := h.pow L.length
    rw [one_pow] at x
    have e := h.symm.mul_right (ofDigits b L)
    rw [one_mul] at e
    simpa only [one_mul] using (ih.trans e).add (x.mul_right d)

theorem residue {b m : ℕ} (hb : 1<b) (h : b ≡ 1 [MOD m]) (n : ℕ) :
    rev b n ≡ n [MOD m] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,zero]
    by_cases d : b∣n
    · obtain ⟨j,rfl⟩ := d
      rw [trailing hb]
      exact (ih j (by
        have u : j≠0 := fun e => z (by rw [e,mul_zero])
        simpa using Nat.mul_lt_mul_of_pos_right hb (Nat.pos_of_ne_zero u))).mul_left b
    · rw [plain d]
      have a := residueWord h (digits b n)
      rwa [ofDigits_digits] at a

theorem sameResidues {b m : ℕ} (h : 3≤b) :
    (∀ n, rev b n ≡ n [MOD m]) ↔ m ∣ b-1 := by
  constructor
  · intro p
    have e := encoded (L:=[1]) (by omega : 1<b) (by omega : 0<2) (by omega)
      (by simp;omega) (by simp)
    have v := p (ofDigits b [2,1])
    rw [e] at v
    change 1+b*(2+b*0) ≡ 2+b*(1+b*0) [MOD m] at v
    have a := (modEq_iff_dvd' (by omega : 2+b*(1+b*0)≤1+b*(2+b*0))).mp v.symm
    rwa [show 1+b*(2+b*0)-(2+b*(1+b*0))=b-1 by omega] at a
  · intro p
    exact residue (by omega) ((modEq_iff_dvd' (by omega : 1≤b)).mpr p).symm

theorem baseFive (n : ℕ) : rev 5 n % 4=n%4 := residue (by omega : 1<5) (m:=4) (by rfl) n

def Good (m : ℕ) := ∀ n, m∣n → m∣rev 9 n

lemma removeNine (m : ℕ) : Good (9*m) ↔ Good m := by
  constructor
  · intro h n d
    have e := h (9*n) (Nat.mul_dvd_mul_left _ d)
    rw [trailing (by omega : 1<9)] at e
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) e
  · intro h n d
    obtain ⟨q,rfl⟩ := d
    rw [mul_assoc,trailing (by omega : 1<9)]
    exact Nat.mul_dvd_mul_left _ (h _ (dvd_mul_right _ _))

theorem reversedWord {b m : ℕ} (h : b^2 ≡ 1 [MOD m]) (L : List ℕ) :
    ofDigits b L.reverse ≡ b^(L.length+1)*ofDigits b L [MOD m] := by
  induction L with
  | nil => simp;exact ModEq.refl _
  | cons d L ih =>
    have u : b^L.length ≡ b^(L.length+2) [MOD m] := by
      rw [pow_add];simpa only [mul_one] using h.symm.mul_left (b^L.length)
    rw [ofDigits_reverse_cons,ofDigits_cons,List.length_cons,mul_add,add_comm (ofDigits b L.reverse)]
    have v := (u.mul_right d).add (ih.trans (u.mul_right b |>.mul_right (ofDigits b L)))
    simpa only [pow_succ,mul_assoc] using v

theorem small {m : ℕ} (h : m∣80) : Good m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u
    by_cases z : n=0
    · simp [z]
    by_cases d : 9∣n
    · obtain ⟨j,rfl⟩ := d
      have e : 9^2 ≡ 1 [MOD m] := ModEq.of_dvd h (by rfl)
      have v := dvd_mul_of_dvd_right u 9
      rw [← mul_assoc,← sq] at v
      have l := ((e.mul_right j).dvd_iff dvd_rfl).mp v
      rw [one_mul] at l
      rw [trailing (by omega : 1<9)]
      exact dvd_mul_of_dvd_right (ih j (by omega) l) _
    · rw [plain d]
      have g := reversedWord (b:=9) (ModEq.of_dvd h (by rfl : 9^2 ≡ 1 [MOD 80])) (digits 9 n)
      rw [ofDigits_digits] at g
      exact (g.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_right u _)

#print axioms sameResidues
#print axioms baseFive
#print axioms removeNine
#print axioms small

def B (r : ℕ) := 9^(r+2)
def full (r : ℕ) := List.replicate (r+1) 8
def gap (r : ℕ) := List.replicate (r+1) 0

lemma nines (r : ℕ) : ofDigits 9 (List.replicate r 8)+1=9^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,ofDigits_cons,pow_succ,← ih]
    ring

lemma shared (r : ℕ) : B r=9*(ofDigits 9 (full r)+1) := by
  rw [B,full,nines,pow_succ' _ (r+1)]

theorem testOne (r : ℕ) : rev 9 (3*(B r-1))=7*(B r-1) := by
  have e := encoded (L:=full r++[2]) (by omega : 1<9) (by omega : 0<6) (by omega)
    (by simp [full]) (by intro h;change ((6::full r)++[2]).getLast h≠0;rw [List.getLast_append_singleton];omega)
  have f : (6::(full r++[2])).reverse = 2::(full r++[6]) := by
    simp [full]
  rw [f,ofDigits_cons,ofDigits_cons,ofDigits_append,ofDigits_append,
    ofDigits_singleton,ofDigits_singleton] at e
  have l : (9:ℕ)^(full r).length=ofDigits 9 (full r)+1 := by
    rw [full,List.length_replicate,nines]
  rw [l] at e
  rw [shared]
  convert e using 2 <;> omega

theorem testTwo (r : ℕ) :
    9*rev 9 ((B r-1)*(B r+10))+9*(B r-1)=80*B r^2 := by
  let a := full r
  let z := gap r
  have e := encoded (L:=7::(a++z++[1])) (by omega : 1<9) (by omega : 0<8) (by omega)
    (by simp [a,z,full,gap])
    (by intro h;change ((8::7::(a++z))++[1]).getLast h≠0;rw [List.getLast_append_singleton];omega)
  have f : (8::7::(a++z++[1])).reverse = 1::(z++(a++[7,8])) := by
    simp [a,z,full,gap]
  have l : 9^a.length=ofDigits 9 a+1 := by
    rw [show a=full r from rfl,full,List.length_replicate,nines]
  have q : 9^z.length=ofDigits 9 a+1 := by
    simp only [z,a,gap,full,List.length_replicate,nines]
  have v : ofDigits 9 z=0 := ofDigits_replicate_zero
  rw [f,List.append_assoc,ofDigits_cons,ofDigits_cons,ofDigits_append,ofDigits_append,
    ofDigits_singleton,ofDigits_cons,ofDigits_append,ofDigits_append,
    show ofDigits 9 [7,8]=79 by rfl,l,q,v] at e
  have b : B r=9*(ofDigits 9 a+1) := shared r
  have g : B r-1=9*ofDigits 9 a+8 := by omega
  have eq : (B r-1)*(B r+10) = 8+9*(7+9*(ofDigits 9 a+(ofDigits 9 a+1)*
      (0+(ofDigits 9 a+1)*1))) := by rw [g,b];ring
  rw [eq,e,g,b]
  ring

lemma power {m : ℕ} (p : 0<m) (u : ¬3∣m) : ∃ r : ℕ, m∣B r-1 := by
  have h : Coprime 9 m := (prime_three.coprime_iff_not_dvd.mpr u).pow_left 2
  have v := (ModEq.pow_totient h).pow 2
  rw [one_pow,← pow_mul] at v
  have w := totient_pos.mpr p
  refine ⟨m.totient*2-2,?_⟩
  rw [B,Nat.sub_add_cancel (by omega)]
  exact (modEq_iff_dvd' (show 1≤9^(m.totient*2) by exact Nat.succ_le_of_lt (by positivity))).mp v.symm

lemma multiple {m : ℕ} (p : 0<m) (u : ¬9∣m) : ∃ r : ℕ, m ∣ 3*(B r-1) := by
  by_cases h : 3∣m
  · obtain ⟨d,rfl⟩ := h
    have x : ¬3∣d := fun g => u (Nat.mul_dvd_mul_left 3 g)
    obtain ⟨r,a⟩ := power (by omega : 0<d) x
    exact ⟨r,Nat.mul_dvd_mul_left _ a⟩
  · obtain ⟨r,a⟩ := power p h
    exact ⟨r,dvd_mul_of_dvd_right a 3⟩

theorem necessary {m : ℕ} (p : 0<m) (u : ¬9∣m) (h : Good m) : m∣80 := by
  obtain ⟨r,a⟩ := multiple p u
  have b := h _ a
  rw [testOne] at b
  have d : m ∣ B r-1 := by
    have c := Nat.dvd_sub b (dvd_mul_of_dvd_right a 2)
    rwa [show 7*(B r-1)-2*(3*(B r-1))=B r-1 by omega] at c
  have t := h _ (dvd_mul_of_dvd_left d (B r+10))
  have v := dvd_add (dvd_mul_of_dvd_right t 9) (dvd_mul_of_dvd_right d 9)
  rw [testTwo] at v
  have e := (modEq_iff_dvd' (show 1≤B r by unfold B;exact Nat.succ_le_of_lt (by positivity))).mpr d
  have b' := (((e.pow 2).mul_left 80).dvd_iff dvd_rfl).mpr v
  simpa using b'

theorem classify {m : ℕ} (p : 0<m) :
    Good m ↔ ∃ t d : ℕ, m=9^t*d ∧ d∣80 := by
  constructor
  · induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro h
      by_cases z : 9∣m
      · obtain ⟨n,rfl⟩ := z
        obtain ⟨t,d,e,v⟩ := ih n (by omega) (by omega) ((removeNine n).mp h)
        exact ⟨t+1,d,by rw [e,pow_succ',mul_assoc],v⟩
      · exact ⟨0,m,by simp,necessary p z h⟩
  · rintro ⟨t,d,rfl,h⟩
    clear p
    induction t with
    | zero => simpa using small h
    | succ t ih =>
      rw [pow_succ',mul_assoc,removeNine]
      exact ih

theorem missed : Good 9 := by
  apply (classify (by omega : 0<9)).mpr
  exact ⟨1,1,by simp,one_dvd _⟩

theorem falsePower : ¬Good (2^5) := by
  intro h
  have e := necessary (by norm_num : 0<(2:ℕ)^5) (by norm_num) h
  norm_num at e

#print axioms testOne
#print axioms testTwo
#print axioms necessary
#print axioms classify
#print axioms missed
#print axioms falsePower

theorem core {b n : ℕ} (p : 1<b) (u : ¬b∣n) (t : ℕ) :
    rev b (b^t*n)=b^t*ofDigits b (digits b n).reverse := by
  induction t with
  | zero => rw [pow_zero,one_mul,one_mul,plain u]
  | succ t ih => rw [pow_succ',mul_assoc,trailing p,ih,mul_assoc]

theorem thirtyTwo : rev 9 32=48 := by
  have e := encoded (L:=[3]) (by omega : 1<9) (by omega : 0<5) (by omega)
      (by simp) (by simp)
  exact e

#print axioms core
#print axioms thirtyTwo

end NineReverse
end
