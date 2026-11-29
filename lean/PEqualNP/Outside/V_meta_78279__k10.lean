import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78279__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeac8eac0eac8e080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (6, 38), (9, 13), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 6, 6, 9, 9, 9, 10, 11, 11, 11, 12, 12, 17, 17, 18, 18, 20, 21, 21, 24, 26, 26, 28, 28, 33, 34, 35, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 19, 7, 13, 7, 14, 22, 38, 13, 25, 41, 14, 15, 27, 43, 13, 14, 19, 25, 19, 22, 22, 23, 29, 25, 27, 30, 29, 30, 41, 38, 39, 43, 51, 38, 39, 45, 41, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [6610258105095, 6618746850567, 19817030682390, 13219994076942, 18730454486553, 37409318833446, 12120835165703, 28660418348825, 23128500997657, 13220263103758, 38508830461222, 19817164901910, 19817568801558, 19864695148051, 18730942272281, 28660519013651, 55126007351091, 46329913804587, 55186773904691, 44019222972201, 11021475980814, 37409352388134, 19817131740438, 38521664835113]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 97
  | 6 => 905
  | 7 => 771
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa24a38d9a08f0af99fa1b2999f36a4059e062d8799bd0b2a9431289d8fec04968f4176b6876cbfce830f3f49812f3f897f03ebad7d4f84c87c8508f27c7c2c5a7c503af4770be84b6a0153b269904ec9685c68c26231372d621132f960bae5f659df37c55564b3c6546e18884e8009814d0bc2944ba9d3944b6bb72d4b0ad5ff46079743457a83133dd686e53cf59fa73ad38aef396201db377d550c377c4b0132dec1332ed033f12ece78632db2c62c23239c112308c9ba21b6efb6202215df1b55926a1a077bf218f7c7ad154f5d5e10bd4733108dd2b30e8448e00d213aee0cf470af0ca3b5de07ab2d8506f786ca068d764f045c482f02e354b5000ba6f9
  | 5, 0, 1 => 0xfdb230ecfbb1f1fbfa210620f8ff5047f8a9c0f9f71c1030f64a40c0f003bf1aef0653aeeeaa3e13eda5bdf1e9701323e91d58f2e22d262ae0bef5dfde56981fdd1a5b1cdc6cdcf7d273e05ed073a16dcfd47ec7ce3960bbcba49ca0c8373744c10efda3ba346190b5a82bdcb434601db42c2f66ae4d8fd7ab23472da7fed1d9a2ff1743
  | 6, 0, 0 => 0x11418fe410ee966510d8560010baeea5108dfb000fbf8a010fb57c4d0fa4d98d0f84eaa20eccb7400ea563de0da2053a0d8687440ce919930cdf040e0c76b2fc0c6789270c5be1980c39e7af0baab2fc0b760dc10abd54ce0a839a020a5a9dcf0a077844097f425508eb11d108d38c960892ea83088dd897088b9c37082a1dbb07ab2d85071ebcc6071421fb070b6e2706b6b95906057a0605ff18740573298d0567fa510524aa2c04e5b2ec04e437fd0496165b046755160445ec040438fa7d03fe10b503ea3e7403e8417903b92f8603ac249f02f2e5b202d338cd027b432e023e594801766d8100ae95180084b00c00412c3d0036e8be0024af720010041b
  | 6, 0, 1 => 0x223769d321f40ce021d6d25821bc88db21369d99212acd6b20a99be12090380e204765262039fdd7201ddecc2014b8841fe205301eef54901ec054711ea65d111e90bd9f1dfc4fb01de8e6291db48e521daf23d21d7550671d0f04c81cb356241bdc203c1bba40231b8989a61b061d441af080381ae554351acafc521a15fd511a00311a19b9c868195dd60e19264f9419084dea18a1f77718917f94185ae160184d71d41841966d183d5a6b17b900e11783d36c17802805173fcca616a7fb44167b58e81658ec5615464706153315f2151b48d314ab877814912f95146dd678143418a713e889c513b13c8e128e1422126c23b3122e34fb1182c6e911465b48
  | 6, 0, 2 => 0x3bcc4b8e3babd8623b7a7d2d3b113a1f3a728eb639a6d15b395f96ae394fcac6390d0b54381d549c3818317e37a5d9b53741517d371fff313690e87b36874aba362870753582312935389f9734bd92e3344e166f340c055d33fcfe1833c6beda3376f8993342c8b8329818b032008a2931e387df30b17a1b308b8d4b3020be7a2fe2e0532f3679eb2f364e4c2eaac7592d7eac952cfd4cb22c80035c2c05dd8b2ac4e6222aaf4fd82a77ad5e29cdbc9d298caa25296c544029676491293a4a2329149da628f9fc7728d427a8286cb4d52866bf56285367de27bf8f0327ab8edf270995442667716325b515bc2470566624313815241a1c8a23a8da9422abcb44
  | 6, 0, 3 => 0x4ccd68b54c272b804b7bf8094b3060ba4af0b99a4add3fb54a5305234a4de9fd4a4282984a0e520d499b524549875221494d6eaf494735504926b510491276ac48ea49724877f1a94813697147a969a64798997146f8474e46c6d65b45eb319d45d63c9845701e22453591d244ff282544e317154487715b44290d3c4421a80f43cfd022439c615843611f16433fa33f431c26fb431260db42a5c751421efd3341f44f354197cdb14183cd8d41814761417c5d42417ae7e74177077d40d79020405999613fa021c53f313b653ef14cd93eebff8f3ebf5c103e51fe3b3e26d9273de802233d9603653d8957bc3d7b1e3a3d3209773cc117773c51eb423bd5ac93
  | 6, 0, 4 => 0x5f734c1e5f4a5e6d5f16df6a5ef83f6a5e976f455e71f8f65e4e12195dd275755d6eca4c5d3edab75d03b9ec5cfc72835cebcd5e5c83831c5b27aa8e5ae82afe5a86b4fa5a85e4375a8420be5a2cc3f459ac5ac4592a4abf591091b058d7e68458bcfd23588e546458814a3c58048aff57be53ea5798a8b857050dfa56e5f14b56d8587356803d4a5678c310557784d65511616d54aaa4ce544174af543068025416fb6f540e8d8f540d75f753ab05635391b86c533ce85753334e9952477d7f51a3b2295168226450fcb6f2506d52fe4fce462c4f852c6d4f6f88a34f5a6fd74ecd1a174eccc47a4e8a104e4d3c625a4ce69ba94ce677cb4cd391e84cd1cab5
  | 6, 0, 5 => 0x7078f3cd706fc19e701370f86ff442ca6ff14a9a6fa458616f68b0726eb774166eaf552a6e6a04f06e02eec26df384186deecd436d601cda6d5d4dc16d1d6a706c8913746c5e9d666c55d0e46b417a766b0e643e6acc82b86a2f9d676a0da57669f194fb69904ec96979c24b689eda76684ea6b86821124f67e16b2f6723810466ea28f066e4cb6d66c490a2667b89e26624a083661766a56606f81565ff6a2e6539ae4664f83f6464ef0a7e64818a93646a7475641557546412729763f5d0aa6356820c632c349262d8cb5d62c7ad3b628562b1625d83b862569f216226436761998a686175c9e8614b4db760c081b76071bfa9602bb2d35ff2ebbb5fae7b46
  | 6, 0, 6 => 0x855f5ff68507e9eb84fccbd184f9390c84bd5b5584689b4d840206a983b6318783a276fb8327622b82f7a9aa827d372982771924819b4b088103242c80f382ad7fefa5537f8c211f7f5d02fb7ec2ff147e6b005c7e4fd77a7e2ece907e2bfdb87d3ab3ae7d384bf87ce3df407cc86c177cc59e2c7cc20ffc7be0d6677bc583277a98c0657a5d67a27a43b17a7a1a3cad79e207807976ef16792cb17479265e9d788fac7878734632784a37a478101b4377632503772d50a876e41f85767d73b3764d3db5760b20f27603a2dd75346f6c745d8e6174391d8f74289a0073b23fea73ab0617736c3eab73615797730ae2ca72eb043272d87a3472214a3d71d64e86
  | 6, 0, 7 => 0x9adb35989a42f02f9a3c86029a3032a79a2ec32299a96c169952a78898f5ebb898b5e8a797ef8803979421729678916095d5db9495ce122595779210952c8f219522500394275011934f2dc49347c93992f9ae429291bd31927e36f29237841891d7069f91c3067b91880d4b9180cfe59129b391902d5b0c8fa1088c8f7d1bab8f308dbe8e6a85208e26e5f78d7729948ce6acb38cd7daf68cbfc9ad8c0b847c8b7197cc8b4e15358b34a47b8b3305c98b047cde8ae435ad8adf0bb98a7a9db889bd2e7188d6051288b703e688ad1ada87f329e787d2fee5874d3a8987347efa861e8d068614974685eb68b785d6dadd85d1b7bf85a4a1268577d88585753428
  | 6, 0, 8 => 0xacbd3eedac637b96ab94a992ab55f81eab3644beaaf860f8aa9b5389aa939139aa7c5c56aa4ba25eaa014fa2a99d6bb8a8fc3611a8cc5a0fa8bab558a8255610a801fc3aa7b0e629a76b4f4da750f76aa747bb54a70aed3fa6b9e07fa6768364a60b524da577da2ba4d36ceca4c3d7bca4bc745ba46bee4da406231da39ac362a2dee76ea2d58b6ca2c78c72a2c26954a296fa28a2642b0fa250118ba24a38d9a1ea4d8da1745b98a1648ba4a14b3eada074b5ca9f6861d19f67cab99f4d72d69eaa44479ea165819e2dbe589e2954c09dccd3d09da9f2ea9d1ecbc39cc04a059c8b5c7e9c7675b69c029e899babfd5e9b5bb1f19b5572649b52b2589b27740c
  | 6, 0, 9 => 0xb8fe78c3b8f4941ab8852f28b8835ffeb8459233b7e923a8b7962072b788427ab749d50ab6f1867ab6eb0984b6db8a70b6db23feb6c78a4cb68c65c3b678b1bbb63ea31cb62fce1db6187b80b6142983b5ed3c51b5d4bb52b574c2ceb55ccfa5b533f09fb4a3af31b469308db4081b57b354e1c6b3110d5eb2a179deb2a00218b28503beb244fabcb22e73c4b224595eb2003480b187c3e5b17ce537b110084db0dc99c0b0da6afdb0b7b9bdb0b62913b085bb92b0499080b03b1c5fb0167aacb0041179afedb434afe6968baf81c9c5af197be6aef48215aeb1faadae7a07f8ae651889ae4d8fd7ae110ad7ad975e97ad94f686ad81abe0ad2c0b55acd99b96
  | 6, 0, 10 => 0xc8bad58ec89d7b8fc8897092c87f2059c854559fc85246a6c85012d2c8357b33c7e9128dc7e502ffc711fdfbc6fa342cc63c9f48c5c9a184c576664ec52d6e65c4f23cc7c4a34fb4c49e2c96c463bb14c42bd4cdc406c3f6c3a85e1ec3248b03c2d474bfc2aec2d5c28ba3fdc2688bc0c1fd94bec1e22041c1c0d374c1b27198c1438dfbc0f20695c0eb8503c0aefa8cc076f128c060a091bf54dca4bebd2cbbbe5bd61ebe553d39be3bf042bdbc8780bdb4a5cbbd15572dbd015709bcf80b4bbce92dbfbce537febcd87036bc9fcb20bc2067d6bbf07120bbbfaef8bb9554cdbb339b09bafd75fcbad36796ba26d3d4b9720104b9653685b95247afb8feb566
  | 6, 0, 11 => 0xdcf7b9f8dcda9410dcc9e4eedc240b61dc0d1a39db4326eddb2c04c2da916137d9084f52d8ec8c0ad8326b5dd8078597d7fb8f7bd78489b0d7560820d6d828a2d6a61754d666a11bd51552b6d4f89830d4f23805d4d9d53dd45ab438d454066cd45296d2d43a869fd403029ad3ca8f6fd2b65212d29d8d76d23889ebd222218ed1f8e2cbd1ddd35fd19460c6d0973915d02ede41d000bef7cfd29977cf6ae6fbcf57e870cf171212cf16e621ce00b9e2cdb5173bcdabad43cd530fc0cd029b64ccd7abf8cc68b3bfcc636159cc3dbb03cc2e1990cc03e04ccbcbe9edcb7a0fdfcb5b9707cadec611cad7f953cab7206bca5ff633ca011952c9ccce99c8fb5bd3
  | 6, 0, 12 => 0xefa703a7ef959e75ef8cabc4ef8bcdfbef6b2279ef502352ef12d323eeb6c0aeeeb213ebee39e296ee12c54dee05fc0dedff4ae2ed8df463ed0f2146ecde4c59ecc1a549ec6f887bec41d777ec09b160ebed4b1aebe2db01ebb11d6beb9e1ad9eb1a9bc8ea76f9e3e9c4d5cfe9378b9ce7fc7670e6527f1ce64c99e3e6163fdce5b37e5de59a4bdce54f2f0ae54da7b3e542f83be4db98e8e458c67ce4444f02e43cc951e3e26edde3879866e2ba5319e2295a12e1c1513be17cf3aae1309fe6e12b8cdfe0b0c46fe031007be017b384dfe7fdf1df9bd708deea4cc4ded7a2f6deb9fbbcdea40e09de3eef08de3480bcde29ad41dd8ac6c1dd580b4fdd10cae8
  | 6, 0, 13 => 0xfdb230ecfdaefc54fd93ab53fd8767f2fd76da79fd373359fd03f230fccebbc2fcae0856fc9291c7fc697111fc59569ffc02cecffba0428cfb9a71fefb6d2ecffb10cafdfaeb22b7fad792e2fad3ffe0facfb439fac0f34cfa9321d7fa5536aff9f0e2f7f9e348d9f997bd61f9963cc4f914bcf6f8ab1084f837603df7bad5e3f7b34be2f794c018f78212ccf780de38f77c0b91f760f6a9f7602adcf75143c9f705f1c8f6b5bc52f61649e1f6045146f5ff2455f5e2db17f5dd3d9ff59f4fabf5336212f4fbad49f3ea2c49f3c7c120f3702408f36d449cf35752b0f2ab5983f2a7cb66f225748ef1dfc445f1d10e6ff1b74c4bf0ffaaaeefe61ae5efdc7d24
  | 6, 0, 14 => 0xffe602bdff3a2dc7ff2ee50eff0d80a2feff5658fec627fefe6faf54fdfbf995fdf4a2a0
  | 7, 0, 0 => 0x147be17a147387c814445611141f8fdd140ddc3213ec0a3313b478a2132f5a02131d3b5412374acd122bc8a911f546a611c9fc59116ab8e3108cbea2106602d21044ef600f88aeee0f52f7e70ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270d16e72c0c56f7340c23ba7d0c11c00d0b8bbf6b0b5d6d290ae68dfb0a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810626d89105a02dba058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d038f05d203490f6b0346c6ec02fbbdeb02f5fddb02c7e1c60253480f01dd076b01c0cf2f0122554d00f26ece002f4827
  | 7, 0, 1 => 0x26c74c0626b60929257200952563fe1925029ba324f1d90e24c4815c24bad1af242a74e0241a19e723bebf212358f6eb22f2b390225227cd2232fccd2222d26421f40ce021da3c20216845b4212bd53220bd10b42039fdd71ed943511eb180c41df0a8231dbf2e791d0c61251c91f0b51c7f660e1c1160c61c02e4e51b9b06e31b96e8611ae554351acafc521ab4d5741a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf19570811194d07b418bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a485a01780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147ef837
  | 7, 0, 2 => 0x3d084ce73cd4cbae3cc117773ca49d893c5cd0913c05e1c63bcc4b8e3ba453603b9517d93b8c25f93aefec363a9cdd1a3a4179283a2919be391c69b538b8fc733889bf72386dc67538495668381d549c3818317e37a5d9b5376a4f69375c328c36ce802a36c151b13661bf2535db2393358f846f35895b043578c84e356a86a334d1c21a34bd92e33463105d33ac494933513a6032ba0bc331c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e2301873802ff00c9c2f55b7b22ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002cbbaac62c9d909e2b5379482ad2a9b42aa950482955dcb1292e66d928f2496d28a5bcb4
  | 7, 0, 3 => 0x50c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54e31041e4def43ed4d8180284d2f3c8a4d2885244cfebf194cd3f7294cae6cf64c8d80f44c50a0f34c1021324b8b4c2a4b550f714b36c4a04b0d465449dfd61949d837ae49c137dd48be36e948a30f4847f7376147e5621747c09368479295b9477294e6470ecdb246f3f1d646e757da46d9577146cd9c5045d1eda14541e848452bb7f644efaef644aae862448b58424488eff64433319843cfd02243876b2042a809fe417604ab4125de8a40fd5c89409f8ab4408d4406400015073fe16c1f3fd89f2f3f1911403ef2c9303eca17bc3eb5e2393e51fe3b3e518b853e22f7d83d7b1e3a
  | 7, 0, 4 => 0x6608c413655e0be164c1724564bb1a68644d15206438425e6430b85d63ff7f4763d8096f637ad3176356820c62a89ff762125aeb61b0ce8d60c081b7608a602b603fd0126013f4556001d5a75fecffb25faaa4325eec2d245e4f53365e4e7aea5db7a25f5d3edab75d017f515c6ed33a5bcd8fcd5b8b47325b1760205ab5abb15a910ab55a24f22f5a0f56b159bf3e13595bb8d4592b668a58bcfd2358871ddb58845ced57c4634857be53ea56c7b29456713ef9563d6c9d563a3637560409b255fdc57d55e7a0d6555e780a54bb116254aaa4ce53ab05635391b86c538ed0be537f76e65310cae852b23514526f455b52652dd55164663951529dc450d632f7
  | 7, 0, 5 => 0x7db0481d7d55c27b7cc8e7197c3a52057b7c8fb07ac3e1087a98c0657a5ac6337a3e2a5c79ff8fe979fc07f6795af53878e4f5a278ba6f2e78101b4377cbd182773a3b4c770282c076abcfae764d3db575a337077547f2db748bed8274289a00739f2b397278be2071e3fb2171cfa26f719204c571631f67711403f870f150466f36b6b86f1f7e7a6ee55b736d7b8cdc6d5d4dc16cb455396c96dad26bf88c416bee9c076bbf6b7e6afb3f026ad542766a75398c6a2f9d676a04d46d69da458569904ec96986998d69415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec566ea28f0664a2e4d6640f86d
  | 7, 0, 6 => 0x92a935379244de839242763791ffdd0791869cbe911bcb6190dec3a290943691906c6bd9902d5b0c900cc7b68ff96af68f8b65ae8f0950aa8ed4acb68e6a85208dfd48df8d8425078cd7daf68cac4f718c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d3288a713de389bf9e39895dd9a1895198f188c8f86088ad1ada878389bf87263362868acfaf861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f377784fccbd184d2c17584689b4d84613cd484135e9584013fe783b31a7d83490ab0831991368302b3d682e694cb824f20f6824ebd768130b34b8128f3f380b185228077f719804dee4d7f2d59fd7dd7bdf57dc3c7c3
  | 7, 0, 7 => 0xa7376a35a6ea9da8a6bea662a64e8b36a5ef21d7a5dd0329a5cfa42ba5937c4ea42a80b8a4234630a3dc3944a3bebdf8a3ac4ce7a304b735a1f4e361a0e18795a0c6aa12a07a6a93a039bc45a022680c9e60f45a9e2954c09deb9d439de979739de491ff9dd97e959cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89a31aaa699d4553f9972845b98fd6fd7988b180e9839f57d97e4107297aac5429794217297941ecf96f519d9967edfc8966e67f095feb81b9595db79956af0e495546bd094ffe11f94ea215094dbd1b494acc9529492ddb29477c9879437159c935864a69353153f
  | 7, 0, 8 => 0xbd15572dbd015709bc1d1430bb5f66ffbab4727aba6f74b5ba47a138ba2b822dba11faf3b9eea521b9653685b8db3bf4b8b93da7b7f96484b7aa7e56b7794bf6b749d50ab6e02c80b68c65c3b5e0fc76b5c668b8b4659c05b40dd47bb40748eeb275c1e6b19e29acb1838f47b158ad0fb14a7c74b110084db0bd8805b0b62913b0b06ff8b084e60eb03b1c5fb0316723afe37ca7af99e6ccaf359018af0a244eaef48215ae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96ac719787ac584a90aba7945fab7128a0ab1ee052aabb0592aa7319c3aa6baa8baa014fa2a99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7
  | 7, 0, 9 => 0xd358ca24d2c7c583d2b37aa2d271ba71d24ac501d189d4a1d175aa0ed111535ad0bc3a17cff609b7cedaf033ced40b9cce16f6e3ce00b9e2cdef810bcdc8ba32cd52d7cdcb78c448cad7f953ca94fea2c9d81675c9ad816cc98e47ffc972257ac90dcec6c87c4895c8357a45c82a4e78c7abb727c708d5a6c68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c4cca2acc47d69b0c43bc065c3827a75c3753fb4c3101f35c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0cf08e9c0a94172c09467eac08ae272c088584ac060a091c0510313c02871dec026c9e4bfb0bb14bf75efa6bf488357bebd2cbbbe769f18be620e8cbe01f3a8bdbc8780
  | 7, 0, 10 => 0xe9a9cac8e9a376e3e9877a69e9430aa7e8f3ed30e8a202a5e7baf5ffe78c552be7311744e72b167be6527f1ce604fcffe5f93c5de5f2c308e59e6d1ae50d18f3e47a7377e45de151e4386609e3412cc1e2760958e2295a12e1f09bdde1edd638e183f5d5e17cf3aae173acfee010dfbadfb8f64bdf1b03fdde7c5035de53bb01ddb2f137dd44ebefdcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db4ac3addb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da5e734eda067d68d99ad6ebd982c8fbd916e5cfd80e38fad7fdd228d7fb8f7bd7c3a15ed7a32b09d71460e3d6a4388cd673bc16d6363344d5f72ec6d4b5a9d7d43a869fd35f5289
  | 7, 0, 11 => 0xff0a3806fee73185fee14d72febb539efe971ab2fe64aba8fdf4a2a0fd76da79fd373359fd1304b1fcd4c3e5fc4e4806fbadfa39fba0a51cfb6d2ecffb23d5c7fab21684faa3a2ccfa359d84f9f4960ff9554771f92dd199f8ec2452f85d4df5f8037aa5f77c0b91f75ba0adf61649e1f542c7dcf46969daf3caa704f3c7c120f31b7ab4f303c3f4f2f404dcf29bf981f1dccc71f071128bf05ab396efdc7d24efb5a3deef2e9b0feee8ad45eeca28f2ee9b0dd6ee18b783ee12c54dedbd194fedacebaced6973f8ece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb406b8feace13c6eac36ef1eab44034eaac3b0bea5d0618e9e3dfc4
  | 7, 0, 12 => 0xffb3f673ff33d146ff123350
  | 8, 0, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec96356820c62a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0, 0 => 0x69904ec9
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000aaaa0000aaaa00005f5f00005f5f0000555500005555000033330000333300000fff00000fff00000f0f0000ffff00000f0f00000f0f000000ff0000ffff000000ff000000ff0000000f0000ffff00000000ffffffff00000000ffff000000000000fff0fff000000000ffccffcc00000000ff00ff0000000000fafafafa00000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa000000005f5f5f5f000000005555ffff0000000055555555000000003333ffff0000000033333333000000000fff0fff000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0x505050505050505030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc00aa00aa00aa00aa00550055005500550033ffff0033ffff003300ff003300ff00330033ffffffff0033003300330033000f000fffffffff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffcc0000ffcc0000ff000000ff000000fafa0000fafa0000f0f00000f0f00000eeee0000eeee
  | 0, 2 => 0x3232323232323232303030303030303022222222222222221f1f1f1f1f1f1f1f11ff11ff11ff11ff11331133113311331111ffff1111ffff11111111ffffffff11111111111111110fff0fff0fff0fff0fff0fff000000000fff00000fff00000ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a05ff05ff05ff05ff0505ffff0505ffff05050f0f05050f0f05050505ffffffff
  | 0, 3 => 0x55775577557755775555ffff5555ffff5555ffff000000005555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa555555555555555555555555000000005555000055550000554455445544554455005500550055005050f0f05050f0f0505050505050505044cc44cc44cc44cc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333ffff000000003333cccc3333cccc33333f3f33333f3f33333333ffffffff33333333cccccccc33333333333333333333333300000000333330303333303033330000333300003300ff003300ff003300330033003300
  | 0, 4 => 0xaaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00ff00aa00ff00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0ffffa0a0ffffa0a0a0a0ffffffffa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5f5f5f5f000000005f5f00005f5f00005a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa
  | 0, 5 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbb33bb33bb33bb33afafafafafafafafafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaff00000000aaff0000aaff0000aabbaabbaabbaabbaaaaffffaaaaffffaaaaffff00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000ffffffffaaaa0000ffff0000aaaa0000aaaa0000
  | 0, 6 => 0xccccccccccccc0c0cccccccccccc0000cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000ffffffffcccc0000ffff0000cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c0c0c8c8c0c0c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 7 => 0xeeee0000eeee0000eecceecceecceecceecceecccccccccceecceecc00000000eecccccceecccccceecc0000eecc0000eeaaeeaaeeaaeeaaee00ee00ee00ee00ecececececececececcceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ddddddddddddddddcfcfcfcfcfcfcfcfcfcfcfcf00000000cfcf0000cfcf0000cfcccfcccfcccfcccdcdcdcdcdcdcdcdccffccffccffccffccff00ffccff00ffccccffffccccffffccccffff00000000cccccfcfcccccfcfccccccccffffffffcccccccccccccccc
  | 0, 8 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000fffff000fffff000f000fffffffff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeeaaaaeeeeaaaa
  | 0, 9 => 0xfcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafafafafafafa0000fafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0faf000000000faf0f0f0faf0f0f0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f0f0f3f3f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ffff0000fffff0f0ffff00000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 0, 10 => 0xff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefe00000000fefe0000fefe0000fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0
  | 0, 11 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc000000000ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff00ff88ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff00ff00ff55ff5500000000ff55ff00ff55ff00ff33ff33ff33ff33ff11ff11ff11ff11ff0fff0fff0fff0fff05ff05ff05ff05ff00ffffff00ffffff00ffff0000ffffff00ffff00000000
  | 0, 12 => 0xffff0033ffff0033ffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffc00000000fffc0000fffc0000fffafffafffafffafffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0fff00000fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0f0f0fff0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffee00000000ffee0000ffee0000ffccffccffccffccffccffccffcc0000ffccffccff00ff00
  | 0, 13 => 0xffffeeeeffff0000ffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8080ffff8080ffff5555ffff5555ffff5555ffff0000ffff5500ffff5500ffff3333ffff3333ffff3333ffff0000ffff3030ffff3030ffff1111ffff1111ffff0f0fffff0f0fffff0505ffff0505ffff00ffffff00ff
  | 0, 14 => 0xffffffff000f000fffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff000000000ffffffccffffffccffffffccffff0000ffffffcc00000000ffffffc0ffff0000ffffffaaffffffaaffffff55ffff0000ffffff00ffffff00ffffff00fffff000ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafaffff0000fffffafa00000000fffffaf0ffff0000fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffffa0a0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff0a0fffff0a0fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 0, 15 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000ffffffff80808080ffffffff55555555ffffffff55550000ffffffff55005500ffffffff33333333ffffffff33330000ffffffff30303030ffffffff11111111ffffffff0f0f0f0fffffffff0f0f0000ffffffff05050505ffffffff00ff00ffffffffff00ff0000ffffffff00aa00aaffffffff00330033
  | 1, 0 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000ffffffffffffccccffffffffffffaaaaffffffffffffa0a0ffffffffffff0000fffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffcc0000ffffffffffaaffaaffffffffffaa0000ffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffcfc0000fffffffffafafafafffffffffafa0000fffffffff0f0f0f0fffffffff0f0f000fffffffff0f0a0a0fffffffff0f00000fffffffff0a0f0a0fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeee0000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30f0001e3cc0001ba000770f000f9f8007ffcc003e4400188f0000cf080061c30000ffe0007fff00038f8007fffc000e3e0007f0300007f8007fffc0001fe00000ff00000f8007fffc000001fffffff0000007ff80000000001fe1fffc0000007c67ffcc000001f01ff00000000639fdffc0000018e180fc0000001b79fffc00000061878f30000000319dc3c000001f3ffff30000007ce7fffc000001f3988f0000000679ffffc0000019e7870c0000001ff9fffc00000071fffff0000001c79fc0c0000000ffffff00000003f803fc000000001ffff
  | 0, 1 => 0x38c3811c60200020c202106070007ffff83fffffc1ffffe000000007ff8003fffc001fc1fffffffff07f07ffc07fc001fc1fe0fe00ff07f07f800000001fc001ffe000007f00003f800001cc1fa0e600ff070070038003f01bc1be0de00ff00c00f006003cc18c1ba0c6000f01c01100e003c01cfffe0e7ffff07307f839803fc1cc1c3fffffff0730708398003003c03ffffffff00f00f8078000c003ffffffffff000ffffff80000003ffe001ffff000fff80000000003e3c001fff3000f800007fc000031fa001f7ff000c70000603f0000dbe0007fff
  | 0, 2 => 0xc73c70e39e1c331c31c18e1800c06306083181c33e7fe7ff3fff03cffcffe7fe03ff3cf3c39e7800cc90fffe487ffff243241fffffffc90c9064860000ffcffe7fe7fff3ff3ff80000000ffc0007fe00003f03f01f81fff0ffcffe7fe7f0f38ffff9c7ffffce3fffe000000038fc701c7e03f0e3ce3ffffffff38f38fe38603f0e3ce3e71e7f0338f38f80000000e3c001ffe000038f0001c780000e30e3c7187f033803801c01fc00c3cc3e61e7f0330c30f1861e00c00c03a00677033ff3ff9ff823fce33ffe719ffff38c38f9c61fc0ce30e05fffffff
  | 0, 3 => 0xfffff1fffe23f3e73ffff39fffff9cfff80000003e701bbf38770ff9cf917fffffffe73e440c6770ff9cf917ce623c3e73e440000000f9c0007ce00003e33e05f1988f0f80f807c0620030431c182180fcc10c10608603c0c30c3c61808f330c301186023c3fffffffffff0ff7cf7f7be7e03fffffc7fff8f0ccffcffe7fe1fff23323d91987f3cf3fffe79fffff3cfffe0000000cf330f6799e3cf3cffff9e7ff0fcf3cf0ffffffff3cf3c261878f3cf3cf0e79e1c333cf3c20000000cf3c70679e00333cc0019e60000c80f806407fc032032019018700
  | 0, 4 => 0x63000000000001801b80c0770f0600600301dc30000038000770301c01100e1dfc0003e00001ff000000007c07fc00000000000770000000000000000000000000000006006e0301c03cfb0f847d8080c060fff8307fffc180181fffffff060060030000301801800000000060000030000000000000000000c90c9e6487c00c000038000700300000e0000000000000000000000000000001c0000000000000000fffff1fffe3ff0dbcd866de0ffcf9ff9ffcffffcfe7fe7e0000000f9f0007cf8000304f07b827f7f3fffffffffe23fff8ffbbfc7880f
  | 0, 5 => 0x33cf3fb9e7f70fcf3cf0e79fdc30fbcfbe7de7f0f3ef38f9f79fc0c1fc1fe0fe77ff07f07f800000001fc0000fe000007307e8399dc3c18fffe0c7ffff063fff8000000018c1bbfffffff06306e8319dc3c18c1ba0c6000c06306e8318000018c1ba000770306306e8001dc0018c1ba0c0000c06306e8001c00c18c1bbf3988f006306e8000000018c1800c6770c06300e0319dc0c18c0000c677000630600318003018c0380c67003063f91031e23c018c001fffffff0630007ff8000018c0000c60000
  | 0, 6 => 0x30c30f186003c0c30c3c618000030c30f1801e000c30c3c00070f330c30f000003c0c30c3c000700330c30f679e1c30c30c3c000000030c3001861e3c0c30c00618780030c00e1861c3ccc3000061800f030c00e1861c00cc333c2619870c30c0007ffffffcc30001ffe000030c00018600000c30000000000030030e1801e3ccc00c0060078f030030e1801e00cdccdc26e6780c3003001801e000c00c0000000003000001800000000003800070f3000000000003c020c20210607f000c00f006003cc0031c000180fc000000638603f000000000000f0
  | 0, 7 => 0x36f0001b780000c30c3c6187ff330c30f1861e3ccc30c3c000000030c30f1861e3ccc30000618000036336e9b19fc3cc00c006007f0036c36f1b61e3fcc30c3c61878f306306e8319dffc18c1ba0c6770f06306e8000000018c1ba0c6770f0630000318000018c1ba0c6770f0000000001dc001801800c000fc000000000003c3e73e7df39f8f338f38f9c79ffcce3ce3e000000038f0001c780000e30e3c7187ff338c38f1c61e3ccdfcdfe6fe78ff37f07f9bf803fcc33ffe619ffff30cfff80000000c30e3e6187ff330c30f7ffffffcc30c3c61878f3
  | 0, 8 => 0xc70c70600603c31c31c18018000c70c70030003f31c31c000000f0c70c70030000331c31c071e7f03c70c70000000031c30018e180f0c70c00638600031c01818e000fcc70000638003c31c01818e0000cc7038fe381fc0f1c0001fffffffc70000638000031c00000000000c60c60630603f300300180180f0c60c606306003303f03f81f8003c00fffe007ffff003001fffffffc00c00600600030030000000000c0000060000000dbcdbe6de7fff36f36f9b780000dbcdbe61878f336f36f8319dc3cdbcdbe000000036f30f1b79e3ccdbc1ba6de770f
  | 0, 9 => 0xf0cf0f7867e3cfc03c01e01f800c73c7ee39fdfff1cf1fb8e60000c73c7ee38603f31cf1fa0c6770fc73c7e800000031cf1c18e780fcc73c70638603f31cc1bb8e6770fc73000639800031c31c18e1f7fcc70c70638603f31c31c00000000c70c70638603f318f1bb8c7f70fc00c006007dc031c31f98e1f0ffc70c70638603f3ff3fc5ff988fccf3cf0e79e1ff33cf3c38e180fccf3c70679e03f33c33c19e180fcc7fc7fe3fe03ff1cf1c38e780fcc70fffe387ffff1c3ffe001ffffc70fff800000031c31c1fffffffc70c70638603f31c31c18e00000
  | 0, 10 => 0xf80f807fffffffe03e01f01ff00f80f807c060003e03e01f000000f80f806007dc03e03e018018000f80f801801fc03e03e006007800f80f800001dc03e03e000fe00fff80f8000000003e03001f01f700f80c007c060003e00c01f007f00f803007c01e003e00001f007700f8007ffc0003ffe00001ffffffff800007c000003e000000000000f7ff7ffbffffffdffdfe0000000f7f0007bf80003c03c01e01ff00f7cf7f7be7e3ffdf3dfd8e180fcf7cf7f1861e3cfdf3dfc0000000f7cc707be603f3df0c3def878f3f7c0007be00003dc3dc1ee1f8fc
  | 0, 11 => 0xf8cf8f1861e3cfe33e3c0000000f8cf807c67fc03e33e01f01ff00f8c30f7c61e3cfe30001f180000f80f807c07ffc3e03e01f01ff00f80f8000000003e03e01f01ff00fe3feeff1ffc3ff8ffbbf01ff00fe3fee8319dc3ff8ffba0000000fe3f807f1ffc03f8c1bbfc6770ffe30007f180003f83f81fc1ff0cf80f8e7c07fc0fe03e01f01ff00f80f807c07fc03e73e45f39fff0f9cf917c07fc03e73e440000000f9cf807ce7fc03fcffc3fe7ff0cf90f907c87fc03e3fe3ff1fff03f8cf817c67fc03e03ffff01fffff80fff8007ffffe03ffe0000000
  | 0, 12 => 0xfff070fff80033ffc001ffffffffff0007ff80003ffc001f180000fff0007c000003ffc0018e60000fff00063800003ffc0006de0000fff00018600003ffc0000c60000fff0000007ffffffc0000000000ffcfff7fe7ffffff3ffc0000000ffc0007fe00003fcfffbfe7ffffff3ffe80000003fcc001fe60000ff0ff07f87fff3fc3fc1fe00000ff0ff07c07fc03fc3fc18e180fcff0ff000000003fc3e01fe1ff00ff0c707f8603f3fc0001fe00000feffefff7ffffffbffbe0000000fef0007f780003e33e3df19fff3f8cf8f7c600003e33e3df01ff00
  | 0, 13 => 0xfff36ffff80003ffcdbe0000000fff30f7ff9e3cfffcc3dffe0000fff30f1861e3cfffcc3c0000000fff3007ff9e003ffcc01ffe0000fff0007ff803c3ffc001ffe0000fff0007ff80003ffc1bbffe770ffff06efff80003ffc1ba0c6770ffff06e80000003ffc001ffe7700fff0007ff80003ffc181ffe000cfff0607ff80003ffc001ffe0000fff00e7ff9c00fffc001ffe0000ffff917ffe23c3fffe45ffe0000ffff807ffe2003fff3c3fff870cfffcf0fff80003fff1c1fff800cfffc907ffe0003ffce3fffe7f03fff3817ff82003ffc1ffffe00ff
  | 0, 14 => 0xffffff8078000ffffffe001ffffffffff80000003ffffc1ffffffcfffff07ff80003ffffc00000000ffff8f7fffffcffffe3dffe0000ffff8f00000003fffe01ffe0000ffffeefffffc3ffffe45ffe0000ffff807ffffc03fffe01fff8000ffff807ff80003fffe01f01ff00ffff8000000003fffdfdffff8fffffc7effffdffffff1fbffe0000fffc7e80000003fff1c1ffe0000fffc707ffe03f3fff1c1fff8000fffc707ff80033fff1c1ffe0000fffc70638603f3fff1c00000000fffc607ffe0033fff001fff8000fffc007ff80003ffcdbfffe7fff
  | 0, 15 => 0xffffff9861e3cffffffe6180000ffffff9801e003fffffe6000000ffffff800003c3fffffe0000000ffffff80000003fffffe0c6770fffffff83180033fffffe0c60000ffffff8001dc03fffffe0000000ffffff83000033fffffe0c00000ffffff80000003fffffe0007003ffffff80000003fffffe0000000fffffffce623c3fffffff380000fffffffc062003ffffff9e7870cffffffe7980003ffffff8e1800cffffffe4860003fffffe71e7f03ffffff9c780003fffffe7180800ffffff83f803fffffffe0fe0000ffffff8318003ffffffe0e6000c
  | 1, 0 => 0x3fffffffffff00fffffffffe03f3fffffffff8000fffffffff9e3cfffffffffe770ffffffffff80033ffffffffe0000ffffffff87fff3fffffffe00000fffffffc67ffcffffffff180000ffffffff1ffc3ffffffffc60000fffffffc07fc03fffffff018000fffffffc000003ffffffef9f8fffffffffbe00003ffffff8e7f7ffffffffe3980003ffffff8e180fcffffffe3860003ffffff8e0000cffffffe3800003ffffff8c1800cffffffe0060003ffffff8000000ffffff9b79fffffffffe6de0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb37000562d400179a000d51d000b958005328000284400108a00004c0800214200006de0004495000184800774f40006120004400000033000666f40000cc0000095000000000664f4000001fffbb7f0000007ff88908000001ff5bb7d0000007ffeedfc000001f85bb280000007ffeedfc000001cf1997d0000007ffeedfc00000167b38770000002f3acc7c00000173f2a6200000050c665f4000001431086000000026166cf400000098483080000000df8895c00000030fbb3f0000000c38880800000007b997f00000001e8015c000000001993d
  | 0, 1 => 0x208202104060003dfff81ef77fc0f7ffe000448003dfcc81ef75a80f40edfffbbff03d03b7e16eea00f40ec07a00d703d03b000002000f4021ffe224203d00801e801080f40ec07a00d703803301c003540f40ec07a00d703d03b01e8035c0940a804a001701801100c00300003fde001ddbd00003300000254000001fffbb7f00000000000000014021fffbb7f00500800280008003fdffffffff000ff7fff99b08003fde001ddbd000ff780011200003fde001ddbd000fc4800774a0003fde001ddbd000e73000666f4003fde001ddbd
  | 0, 2 => 0x4c24c0a6121c2110110088081084c24c0a6121c2061c63230e660203d03b01e8035c0000000000000000ff7800776f4000001fffbb7f000000000000006fc6fe37e66d71bf1bf800112006fc02037e22421ba1b78dd19b5461c63230e6602187fff8c3ffefc61fffe0004480187e7b0c3eeefc61c633fffff7f18718cf3c775f461c63230e660218718c8001100061c021ffe22421870080c38880861c63230e66021821848c11980061c63230e660210510c0829800861c63230e660203d03b01e8035c003fde001ddbd00018480011000000001fffbb7f
  | 0, 3 => 0xa18a1150c42382863fdf431ddfda18ff78001120286179b430d55da18a117ffeeffe862844bceb39fa18a1150c423828628440000080a1800050c0010286284543108e0a00a00500420828639cd43199fda18a1150c423828f68ed47b08f7a18a1150c4238171d732b8ee70a54554c2a2b842930930298487084ff4fba7fa1f7d3fd3ee9fe87df4c2ff7a6177ef530bfde00044804c2b3726156ad5309712984c7084c24c0fffefdfd30930367b3c774c24c0a6121c2130930200004004c244026120c2130800098402004c2fc4a6177ca13093029848708
  | 0, 4 => 0x5e70080000000179d7babcef71f5e25e6af13dc7579d7babcef71f5da5d5aed3df2170bf12b85ff285c25c4fe17fca1709712b84f7085c25c480011001708000b84220056556e2b2bc47d1811888c0911d460ff7a30776f5181189fffbb7f46046223024475181188000000046000023000001101100880910812512e0929c05c4944b824a701712512e0001000049402024a20021001040801c0000800880401015edaed1f6d63fa3b6bb47db58fe8b9fb9ddcfdbb8ae7ee760004480b9f0085cf8890ae7ee7773f6ee2a3da3b51ec23de8968a944b0837
  | 0, 5 => 0xa38a33000002028e00014700040a00a005004608179d7babcef71f5c25c4ae13dc2179d7babcef71f5e718caf3998097fd7febfef7df5ff5ff800112017fc020bfe22425e75eeaf3bdc7d79fffebcfffbf5e7fff8001120179d7bbfffff7f5e75eeaf3bdc7d79d7babcef71f5e75eeaf39980979d7babcef71f5e75eeae13dc2179d7ba8c0d51d5e75ee8929d05d79d7bb4314c605e75ee8001100179d7babcef71f5e75eeaf3bdc7d79d732bcef70a5e746a2f3acc7d79c4b8bce72175e7a192f3caa8979c021fffbb7f5e70087ff8890979c020bce2202
  | 0, 6 => 0xb3db3f59ede3decf6cfd67a60c2b3db3f5805e282cf6cfd67b78f7b3db3f51c563d6cf6cfc24a7097b3db3f26130e22cf6cfc0004080b3db3f59ede3decf6c3167b7862b3db3f59ede3decf68ed67b38f7b3d12e59e9c15ecf532367aa54ab3d0087ffeedfecf4021ffe2242b3d00859e8810acf40200000000b3db3f59ede3dece2cdd67178f5b25b2e592de0dec02c116017820b00b045805e082c02c100004000b0000058008002cf6cfd67b78f7b3da3b59ece3deaeaacf5751ef5a3da3b51ec63de8e39cd47199fda38a3373c667f68e28cd47118f5
  | 0, 7 => 0xfff0087ff8890bfffffffffffffffffffd9edf3dffffffe0004480fffb3f7ffdebdfffc021ffe2242fe7feeff3ffcfff0bf13f85ff28f7df7f7befe7ffdf7dfdefbf9fffffffffffffffffffffebcef79fffffff80011203ffd7bbffef75ffff0087ff8890bf9ffbbfcfff3ffc2fc4fe17fca39e39cdcf199fde78e7373c667f6cf6cfd67b78f7bbfbbfddfdfbdeefeefe0004480bbf0085df8890aefeeff77f7ef7b3db3f59ede3decf6cfd67b78f7b3d03b59e8835ecf7fff67bfdffb3dfff80011202cf6eff67b7cf7b3db3f7fffeffecf6cfd67b78f7
  | 0, 8 => 0xe78e7373c667f79e39cdc8199a8e78e7373c667f79e39cd47118f5e78e73230246779e39cc30e2282e78e73000002039e39cdcf199fde78e4073c665a39e39cdcf199fde78a3373c463d79e1189cf0915de78184f3c111039e0001fffbb7fe7800073c001039e00000000000e78e7373c667f79e39cdcf199fde60e62730664f7917921c8b992ae40ff7f20776f7903901fffbb7fe40e40720664a39039000000000e4000072000003ffffffffffffffffffffff99b0bffffff67b7cf7ffffffaf3bde7ffffffe0004480fffb3f7ffdebdfffd7bbffef75f
  | 0, 9 => 0xf7df7f7befe7ffd03d11e81f928ffffffffffffffffffffffe66c2fffffff3c777f7fffffebcef79fffffff80011203fff9edfffbbfffffe7b73c667f7ffd7bbffef75ffff0087ff8890bfebfdfff5fffdffaff7f3c777f7febfde0004480ffae737fd6eff7f9ffbbfcfff3ffc2fc4fe17fca3df7dfdefbf9fff7de7b7beee7ff9e39cdcf199fdefaef3f7d67ff7bebbcfcf19dfdefae7377d66ff79e39cdcf199fde7de7b73ee67ff9e39cdcf199fde78ff7f3c777f79e3fde001ddbde78ff7800112039e39cdfffbbffe78e7373c667f79e39cdcf000c0
  | 0, 10 => 0xfc2fc4fffffdfff0bf13f85ff28fc2fc4fe17fca3f0bf13f846600fc2fc4fe17fca3f0bf13c81dd28fc2fc4fe17fca3f0bf136017c20fc2fc4ae13dc23f0bf1207a4457fc2fc480011003f0bf13f85ff28fc2e407e16eca3f0bf13f85ff28fc2b047e15e883f09713f84f708fc20337e108a57f08001fffbb7ffc20007e108803f080000000000fffffffffffffffffffe0004480fff0087ff8890bf0bf13f85ff28f7df7f7befe7ffdf7dfdcf1d9fdf7df7f59ede3dfdf7dfc0004080f7de7b7beee7ffdf6cfdefb78f7f7d0087be8810bde3dddef1f9fd
  | 0, 11 => 0xffffffd9edf3dffffffe0004480ffffccfffffdabffff33f85ff28fffb3f7ffdebdfffc021ffe2242ffaff7ffd7fff7febfdff85ffa8ffaff780011203febf13ff5ff68fe7feeff3ffcfff9ffbbf85ff28fe7feeaf3bdc7ff9ffba0004400fe7fccff3ffcabf9d7bbfcef71ffe70087f38880bf8bf9bfc5ff3dfe7feeff3ffcfff9ff33fcfff2afe2fe6ff17fcf7f6bf57fb5ffe8fdafd5fe17fea3f6bf560004480fdafc4fed7fda3f0bf13f85ff28fc2fc4fe17fca3f1ff33f8fff2afc2fc4fe17fca3f0bfdff85ffbdfc2ff7800776f7f0bfde0004480
  | 0, 12 => 0xfff0087ff8890bffc021fffbb7ffff0087ff8890bffc021ffe2242fff0087e108803ffc021ffe2242fff00873c00103ffc021ffe2242fff00859e8810bffc020bce2202fff008000664f7ffc0200000000fffffffffffffffffffe0004480fff0087ff8890bfffffffffffffffffff80011203ffc021ffe2242ffaff7ffd7fff7febfdfff466c0ffaff7fe17fea3febfdfcf1ddfdffaff780011203febf13ff5ff68ffae737fd6eff7fe8001ff42240fffffffffffffffffffe0004480fff0087ff8890bffffffffffffffffffffff99b0bfffffff85ffa8
  | 0, 13 => 0xfffffffff99b0bfffffe0004480fffb3f7ffdebdfffecfdffe62c2fffb3f59ede3dfffecfc0004080fffb0c7ffde98bffec31ffe6242fffa3b7ffcebdfffe8edffe22c2fffa087ffce98bffd7bbffef75ffff5eefff9990bffd7babcef71ffff5ee80011003ffd733ffef74afff5ccfff9990bffd1a9ffeb35ffff46a7ff8890bffd121ffeb34afff12e7ff9c95fffc0a9ffe3257fffa197ffcab8bffe865ffe22c2fffa087ffca98bffd323ffea74afff4c8fff8990bffd121ffea34afff0087ff8890bffc633ffe6642fff0087ff8890bffc0edffe22d7
  | 0, 14 => 0xffffff8029120bfffffe001ddbdffffff80011203ffffffffffffffffffffff99b0bfffffe0004480ffffffffffffffffffffffe66c2ffffff80011203ffffffffe66c2ffffeefffffdffffff77ffe66c2ffffccfffffdabffff33fffff6affffccfff9990bffff33f85ff28ffffcc80011003fffdfdffffbffffffffffffffffffffffffe66c2ffffff80011203ffffffffe66c2fffe7b7ffeeffffff9edfffbbeafffe7b7ffacf7ffff9edffe22c2fffe7b73c667f7fff9ec0000080fffe6a7ffeedfffff921fffbb6afffe487ff8890bfffffffffffff
  | 0, 15 => 0xffffffd9edf3dfffffff67a64c2ffffffd805f283ffffff6006480ffffffd1c573d7ffffff47044c0ffffffd0057283fffffebcef79fffffffaf3bde7ffffffebce6682ffffffae13de23fffffeb846680ffffffa3035677fffffe8c04480ffffffa2035623fffffe24a7497ffffff8929920bfffffe0405495ffffffd0c53383ffffff43044c0ffffffd0053283fffffe984c788ffffffa6111a03fffffe880c588ffffff80011203fffffe30e6682ffffff8c399a0bfffffe0004480ffffff81e9135ffffffe07a44c2ffffff8129125ffffffe0004480
  | 1, 0 => 0x3fffffffffffeafffffffffffffffffffffffffeafffffffffdfbdfffffffffef7dffffffffffbdf7fffffffffe66c2ffffffffd7fff7ffffffff466c0ffffffffffffffffffffffe66c2ffffffff3ffefffffffffce6682fffffffe17fea3fffffff85ffa8fffffffe119a03ffffffefbfdfffffffffbe9930bffffffffffffffffffffff99b0bffffffcf1ddfdfffffff3c777a3ffffffcf0d5ddfffffff3c11303ffffffcc1ddbdfffffff20776a3ffffffc804480ffffffffffffffffffffffe66c2
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x15e2c6164e0c55001dd6755e3808250015e2c44c858d45000b1484e0579d650015e2c521858c55001212c4e074d815001dd2c5383817d5001dd579212c4d25000e02c44c579db5001dd6755e2c4c450015e380b14e21650019d579213807a50015e2c521858685001212c4e0601d150019d578e02c44d50015e380b14b6165
  | 5, 0, 1 => 0x1212c4e00b61650019d578e02c51a5001dd578b13b4fa5001dd578e02c44f5000b148616350385000e0578b1485ca50019d579212c4665001dd675212c4ca50015e484e02c4275000e02c52176c385001dd578e0724f25000b1484c05f616500121380b15b2165001212c4e05f60d5001dd2c4c05f5c95001dd484e02c54f5
  | 5, 0, 2 => 0x15e380b14e2055000e01e55e485db5001dd57921380a357759d57921380b16000b13817d8584c5001dd674ee5789c50015e2c538381fe5001dd6755e3b49c5001dd6755e3809450015e2c538858655000b157921858d750015e2c4c050e165001dd579212c46950019d484e02c4395001212c4655f61650015e380b14de165
  | 5, 0, 3 => 0xe02c55e485db50015e380b17253c50015e2c521000d45001dd675212c46c500121381d38589c50019d57921380aa5000e02c538858385000e057921858a850015e484e02c5955001212c4e05f21650015e1e521858d450015e380b1825385001dd57938381005001dd674e02c4535001212c5f63817d5001dd578b16b8c65
  | 5, 0, 4 => 0x15e380794e2165001211e4e05f6165001213815e1e5d45001212c4fe74e165001dd579ae380f55001dd675213809b5001dd6755e2c46f5001dd674c92710e50019d484e02c5565001dd67521380805001dd6755e4848d5001212c582858d650015e2c521858d45001dd674e02c50c5001dd484e02c43b5001dd578e02c5135
  | 5, 0, 5 => 0x121380b1579d45001dd579213807c50015e380b14e0005001212c4e08497d5001dd674ee3e08c50015e3813d858a55000b11955e485db5001212c4e05f40050015e2c5c9858c65000e02c55e484155000e02c58d76d0950015e380b14edc650019d579212c4d950015e380b1106165001dd6752f244c65001dd6755e484865
  | 5, 0, 6 => 0x1212c4e05f6165
  | 6, 0, 0 => 0x1dd484b1578e0091800578e02c4a9485c66001dd6755e484b139d800775212c4e05e9d36001dd4855e2c4fe0998007755e381212c41d6001dd674e04f4910e18007755e485063fc8c60019d380b11315e625800484b1578e0675d76001dd3819d2c5380e18007759d3813d4bc916001dd578e02c51472580057921380b16a6166000e02c55e4859d851800578e02c608464266
  | 6, 0, 1 => 0x578e02c5388594006755e2c4658211960015e2c521776163518007755e2c547300266001dd578e02c5a21258007755e380b14d5386001dd578b148465691800775213807974d4d6001dd484e05d4980998007759d484e05789e60015e2c521859c935180077521578b1674fb6000e02c5dd485c60e1800579212c4e07f82660015e484b11959d0958006755e3813d245f36
  | 6, 0, 2 => 0x12138079579d385980067521380b157c106001dd578b1484e03a5800579212c5f6380cf60015e484b11959d7f98007755e2c59d380c26001dd484e0675d3271800674b1578e07751f60015e484e02c4ff4098005792138079098146001212c55e3817a051800774e02c44c579c260015e485062319d859800380b157921675db6001212c55e381dd6718007755e3813d4d4916
  | 6, 0, 3 => 0x15e484b16f4cf7f9800775212c4e05e83860015e380b14f5c9859800774b1380c0579c260019d579211e465051800578e0774b1485c760019d4855e3809c051800579212c5dd380d060019d484e02c49783d8007759d579214188c6001dd6755e2c52e301800775212c55e3819f6001dd675212c5821b5800774b1484e057991600121380797755e7458007759d48575260656
  | 6, 0, 4 => 0x1dd6755e380b11718006755e484e02c50260015e484e02c59d6fd800484e02c4386760d6001dd484e05787969d800578e02c44c09a1660015e2c521676163518007759d578b13ac4560015e38121858b129580077521380b13e0ff6001dd674e02c5270cd800578e02c521675e56001dd674e0484b110d8007759d48575260fe6001dd484e01e438099800578e02c5c9446166
  | 6, 0, 5 => 0x121380b13e19d8598007755e484e06d07e6001212c4e033e160e180057921380b165a1660015e381212c59d4f1800674e0484b14bd396001dd675211e4650e18007755e484e0070a060019d380b15792180d8006755e2c4e0130ea60019d57921381dd3d18007759d484e00e09c60015e380b1132166518007755e380b17251160019d484b1578e0045800484b1380d8579d16
  | 6, 0, 6 => 0x1212c55e381dd6e18007755e2c59d4846360019d578e0484b103d800579212c59d380d16000e02c55e4859d80980077521380b1675526001dd380b14855374d800675212c5ff3603860019d484e02c5dd565800578b11944c676166001dd6755e3b8b1231800484b1578e06e61660019d381212c5390e18007755e380b1130266001dd578b16752135180057921380b13fe006
  | 6, 0, 7 => 0x1dd578e0484b11098007759d578b11944c6001dd484b1608c90998006755e2c521195e860015e380b11319d0958006755e484e02c5e76001dd484b16099d3598007759d2c4c96090e60015e381212c5354e58007759d484e02c4f86001dd675213e0e02318006755e484e07b4786001dd381212c59d5518007759d2c4e05e50960019d578e02c5217b9800578e02c521814266
  | 6, 0, 8 => 0xe02c55e4858976d800484e02c55e74c0060015e484e02c5f6099800578e01e5217261660015e2c59d381fe131800675211e55e3817e6001dd578b16f4cf1318007759d578b13f84c6001dd67521380c927180057921380b16760060015e2c46567521815800484e0578b1775af6001dd484e06747959d800674e02c521624386001dd6755e2c5471c1800380b157921708146
  | 6, 0, 9 => 0x15e4859d2c5f61958007755e484b16b8656001dd6755e2c491319800484e0578b1675f460019d578e01e44c05180057921381f82a42660015e484e01e4a08598007759d380b1485486001dd484b1674e0185800774e02c52170838600121380b174d4d859800484e02c60f579d16001dd675212c55e3358005792138079674006001dd674e05d49813180067521380b1579686
  | 6, 0, 10 => 0x1dd67521380b13bd8007759d380791303860019d380b16350905180057921380b1098146001dd578e02c5384458006755e485f82a46560015e484e02c47e859800579213819d2c4a260019d2c55e3810e051800674e02c52156a0f6001dd578e02c4ee0998007755e48479380ff600121380b157a1674580077521380b174d4d6001dd675214195e27180067521380b10e0b76
  | 6, 0, 11 => 0x19d579212c46505180057921380796759e6001dd674b138038439800578e02c59d484506001dd381212c52f0998007759d578b13b865600121380b10e2166518007759d579212c45f60015e484b17fd9d379800484e02c5dd579d160015e484e01e59d859800484e02c55e74e1660015e484e06d0a08598006755e484e02c80b60015e380b14842648d800484e02c43809a166
  | 6, 0, 12 => 0x1dd484e02c55e69d8007759d380b1590476001dd578e02c5c9145800775211e59d3817d60015e3819d484b17dd80067521380b178c376001dd6755e484e01e5800578e0484b17cc266001dd6755e2c4fe3b5800484b119438676166001212c55e3819d7618007755e484e06d0a060015e381212c5dd66980077521380b10e0266001dd484b13f99d74d80067521578b1774fd6
  | 6, 0, 13 => 0x1dd675212c4650e18007755e2c59d19529600121380b16743878980067521381752601460015e484e0674b11f5800484e02c4386742560015e380b11319d8158007759d57879484c660019d578e02c51b821800579212c5bd33c1460019d4855e2c4fe0518007759d484b14bc656001dd67521380b80c18007759d484e00bc9860015e484b1381a68598006755e381212c4926
  | 6, 0, 14 => 0x1dd578e01e59d4e1800774e02c538579d36001dd578e06d0a04e18007759d578e04b0736001dd57921381a91dd80057921380b1778256001dd578e0674b11d1800674e02c608464386001dd674b1608c9131800380b157921675da60019d579212c5f3195800578e02c5217240060019d578b151cc005180057921380b10019e6001dd484b1674e0395800484e02c60f554266
  | 6, 0, 15 => 0x19d380b14655e6298007755e380b16b84c6000e02c55e485dc859800675212c46583d5560015e484b119426095800484e02c59d579606001dd67521578e01d98007759d4855e380b56001212c59d381fe0e1800578e0674b1486066001dd484b16f4cf0e18007759d484b13f8386001dd675212c55e3d98007755e484e02c4206001dd579212c53519580057921380b1280006
  | 6, 1, 0 => 0x19d484e0578b17858007755e2c4e0098c260019d578e07e0a9131800775212c4cf5797b600121380b174d4d8358007759d380b14d1096001dd484e02c59d59d80067521380790e0146001dd674e02c55e43d800775213819d2c49a6001dd2c5213819d5d98007755e3819d2c4416001dd674b151cc00e1800380b15792170a0360015e3819d2c5f6131800578e01e5dd485c66
  | 6, 1, 1 => 0x19d380b18215e479800774e02c55e4841a6001212c4e05f5dd8598007755e48506230266000e02c55e485dd70580057921380b16740060015e381212c59d85d800579213819d2c4b360015e484b1380ce8598007755e2c5ae380c060015e484e02c49f859800578e02c5217261660019d484b1578e05f9800579212c59d3806a60015e484e02c616679800578b167616484df6
  | 6, 1, 2 => 0xe02c44c0e19d8598007759d578b13dcc06001dd2c4e05f52172580067521380b183c3a60015e2c521858e0351800775211e55e3817a60015e380b1726164818007759d484b13f8c960019d578e02c44c05180057921381dd2c4a160015e2c59d485dd37d8007759d2c521578e860015e484e02c4a0859800578e067616484b060015e484e02c4ff8598007759d2c5210e0c36
  | 6, 1, 3 => 0x19d380b16350980d800578e02c5c9775206001dd6755e2c43e301800380b15792180c266001dd484b1280e05f58007759d380b14bc4c6001212c55e3819d849800578e067521774b0600121380796755e8358007755e484e02c4ff60015e484e02c502099800484e02c5d357a0d67759d2c55e5b521301c00579212c59d864de6001dd578b1675c9319800484e02c59d8715c6
  | 6, 1, 4 => 0x15e484e02c59d8598006755e380794853960019d484e02c4015558007755e3813d674a56001dd484e02c416535800578e02c44c1261660015e380b1281388598006755e380b17cc4c60015e48479380cf8598007755e2c521098d4600121380b1579628598007759d380b11303860015e380b14e1dd8598007755e381212c42260019d484b13615e5fd800675212c582324146
  | 6, 1, 5 => 0x15e484e02c59d67980077521380b13e0266001dd579212c50133d8007755e484e02c5a36001dd578e0281214d98007755e380b14d44c60019d2c4655792180d800578e0484b16b8146001dd578b1195c94458006755e484e02c45860019d579211e5ff361800380b1675218143860019d484e02c4142658007759d2c4c05793f60019d579212c502195800484b13817d676166
  | 6, 1, 6 => 0x1dd578e02c59d4b58007759d484b13983160019d3807957921625800380b177521579d26001dd67521578b11c98007755e3819d2c4b96001dd484b1674e05f58006755e2c5f3380c0600121380b16755e5398007759d57921380b1600121380b1578168598007755e2c465130266001dd4855e2c4e03e9800674e02c44c83d5560015e380b113026095800579212c4c6676166
  | 6, 1, 7 => 0x15e380b1485388598006755e380b13b81460015e3813d2459d859800674e0484b15798f6001dd2c55e3819d4618006755e380b14ed1960015e381212c5ae7cd800578e0484b14d6096001213819d2c5f60e1800484b1578e05e97e6001dd381212c5ae0e18007759d484b13e06560015e380b14e19d859800674b1484e0775786001dd6755e484b13198e0578b126121726167
  | 6, 1, 8 => 0x1dd6755e3813d245800675212c55e381e06001dd484e02c56208d80067521578e05f89c6000e02c5214655e7458006755e380b100d196001dd578e0674b14e1800484e02c59d5783c6001dd675212c4f83f98006755e484e07e07b60015e380b1775210658007755e2c59d484686001dd380795792170980067521381f82a43860015e380b16761b481800578e02c521859c66
  | 6, 1, 9 => 0x19d484e02c43805180057921380b1675ef60019d578b1774e03058007759d578914f4c660019d4855e2c4e03f18007759d579062304c6001dd578e0484b120d800484b1578e05ea12600121380b10e0358598007759d380b13b83860019d381212c52f051800578e02c5dd485c6600121380b17755e0d98006755e380b17751d6001dd578b13804c3a5800674e02c498486036
  | 6, 1, 10 => 0x15e381212c535051800578e0484b1675cc60015e484e0674797b1800579213807909a166001dd484b1195d3535800578b1484e06760b6001212c55e3817a859800579212c4e033c006001dd5799d2c521315800578e02c59d131e56000e02c55e4859d8698007759d484e02c565600121380b157971859800380b1485c65795560015e484b1674e038d8007759d2c55e380526
  | 6, 1, 11 => 0x1212c465579d3859800775212c4e05e97d6001dd57921380790998004855e3809c676166001dd484e02c4382d9800775212c55e3817a60019d381212c5f30e18007759d1e55e3810e60015e381212c59d7c98007755e2c4e02f9c960019d380b11315e80d800380b1676164855d60015e484b11942605180057921380798599460019d578e02c5021318007759d57891380f56
  | 6, 1, 12 => 0x121380b10e0260958007755e484b13901f6000e02c59d485dd575800484e02c59d57a0d6001dd381212c5350e18007755e674b14e0c560015e2c4e048543859800674e02c55e485df60015e484e02c48a8598007759d380984853060015e380b172511815800484b1195dd579d160015e484791959d859800774e0484b14bd356001dd674e01e58d4258007755e2c44c674d46
  | 6, 1, 13 => 0x15e484b1195a68598006755e381212c53960019d578e01e608465800484b1380cf5f6166001dd579212c5a6189800579212c4e033e166001dd380b1579211518007759d579211e46560015e381212c5dd6b58005792138079674256001dd579216d0a01958007759d4855e3809c6001dd674e0484b158d8007759d380b13e04c60019d2c4e03015e80d800775212c4650e0266
  | 6, 1, 14 => 0x1dd6755e1e547301800579212c4e0050d060019d579214188c051800675212c4e0601556001dd674e02c429425800578e02c6086752060015e48479674e07f98006755e484b14e4c66001dd579211e5bd33d8007759d48479578fe600121380b1578265818007755e380b1061116001dd6755e418ee2318006755e484b17fcd86001dd484e02c59d5b18006755e381f8484ac6
  | 6, 1, 15 => 0x15e484e02c4262cd800579212c4e0775a56001212c55e3817e099800774b1484c06757d6000e02c55e4859d631800484b157a16380d660015e484e02c59d415800674b1578e05f90e60019d578e02c4ee409800380b15792170a1660019d380b157921625800484e057a162c4a6600121380b1261d3859800579212c4e0675e96001dd484e02c4262698006755e2c4e02fe086
  | 6, 2, 0 => 0x1dd578e04f4b16b98007759d381212c43460015e484e02c400651800774e02c55e485c26001dd67521381752058007755e2c538380cf60019d381212c5dd56d800578e02c616485c56001dd67521260e032d8006755e381212c40a60015e380b172511051800578e02c608485c66001dd380b1131d353580057921380b1098006001dd675214188c0e18006755e3813d4e4916
  | 6, 2, 1 => 0x19d484e02c5020e180057921380b1096166000e02c44c7755e745800578e01e44c676166001dd674e02c4ee3e1800579212c465674006000e02c44c579d3859800000e02c55e485db50015e484e07e19d2bd8007755e484e02c45960015e2c465485c9859800675212c4655797e6001dd578b1485b733d8007759d380b14856b60015e380b113026051800578b167521350146
  | 6, 2, 2 => 0x1212c55e3819d7f18007759d2c55e380486001dd380b113038099800774b167521350386001dd579213819d3c98006755e380b14880e6001dd3815e2c59d4c58006755e2c465130146001dd4855e3817a271800579212c4a08586560019d380b1486030e18007759d484e0578f060019d484e02c4f80518006755e2c4e07752a6001dd380b1725110e1800675213815e2c4b76
  | 6, 2, 3 => 0x15e38079675218158007759d484e02c43260019d579212c4e1031800484e02c5f8579d160019d380b1579210158007755e484b13fc6560015e484e02c59d7b180077521380b174c3d6000e02c58d4259d8598007759d578e04f48560015e484e02c426859800484e02c55e66e166001dd6755e380791318007755e380b1675166000b1578e04399d8598007755e381b42804c6
  | 6, 2, 4 => 0x1dd675213816d2618007759d48479608c96001dd380b15792142d80057921380b167813600121380b18595e7418007759d2c55e3810e6001dd675212c5661818007759d2c465130386001dd67521380b116d8000015e2c521858d450015e2c4e07f9217258006755e2c521380ea60015e484e02c42667980077521380b1680356001dd6755e300b125580057921380b1859946
  | 6, 2, 5 => 0x1dd484b1674e00b5800484e02c5dd578176001212c4e033d5e835800579212c4a0381fe6001dd484b13817d535800578e02c59d485126000e02c55e485c2869800579212c465676166001dd578b1300cf725800775212c4e05f426600121380b174e165718007759d380b1635096000e02c55e4858d76d8007755e380b1485aa6001dd57921380b10998007759d48498380f96
  | 6, 2, 6 => 0x1dd578e01e5216b98006755e381212c4846001dd675213816a1d580057921381b4281f660019d484e0578797ad800578b1484e06de166001dd578e02c521525800579212c4e01ae16600121380b174d4d051800579212c4656759e6001dd2c5213015e5e98007755e484b1318266001dd3815e2c52170d800484e0578b16761060019d579212c5dd3718006755e484e0020a96
  | 6, 2, 7 => 0x19d484e0774795a5800484b13815e5f61660015e380b1485c4859800484e05d498676166001dd578b138121691800775212c4656757d6000e02c59d4855e839800578e0674b1775376001dd6755e484b1195800484e02c5d37755c60015e484e01e59d7d9800579212c5bd33e16600121380b15799d7898004855e2c4fe6761660015e484e02c59d095800484e02c5f6579d36
  | 6, 2, 8 => 0x1dd484e02c49674d8007759d4848c578fe60015e2c521300cf859800484e02c55e7441460019d578e02a5214e98006755e380b18204e6001dd4855e2c4fe3e98006755e485064088c6001dd675213015e2718007755e2c4c0675436001dd578e02c538099800578b151cc0676166001dd578e02c5250858006755e380b18211960019d2c5213815e649800674e0484b1579f16
  | 6, 2, 9 => 0x121380b10e026051800674e02c55e484556001dd2c55e4859d35d8007759d57879380ee60015e484b13801f8598007759d578b151cc060015e380b11319d0018007759d484e05d4986001212c59d3817d7f9800578e02c44c7261660019d2c55e3817e131800579212c59d381fe6001dd484b16f4cf5f58007755e484b16f4cf6001dd67521578b13f98007755e3813d244266
  | 6, 2, 10 => 0x15e2c521381dd6d9800484e02c438775d1600121380790e19d859800775212c55e3802e600121380b10e1d38598007759d5793d2446560019d578e0484b17918007759d578e02e84460019d57921380790518007759d2c55e130e860015e484b13802638d800578e02c4a08584c60015e484e06d0a00518007755e674b14e0656001dd67521578b11698007759d2c4ee579826
  | 6, 2, 11 => 0x1dd578b1445c935180077521380b1579836001dd674e01e5214bd8007755e381b42c53860015e484e02c41e859800675212c4650e01460015e380b1725218158007755e2c59d484e26001dd578e02c4ff131800578e02c608465c660019d3815e2c5218118007759d380b16345660015e2c4e0301c9859800578b1195dd485c66001dd67521418f8231800675212c5825f8c96
  | 6, 2, 12 => 0x19d3815e2c5214c9800380b16755e4860760015e380b1281218158006755e38079485f360015e381212c5ae85d800484e02c60f555d16001213815e2c5b0859800774e0484b15798e6001dd4855e3819d29d800484e0578b15be166001dd67521380790e1800674e0578b1775336001dd674b15792130d80077521381b4280386001dd2c55e3817a439800578b1484e0506166
  | 6, 2, 13 => 0x15e484e01e42609580077521578e02702660015e380b11319d6798007759d578e02710e6001dd578e01e5214d58007759d579213b07160019d579212c5043618007759d579212f05d600121380b157a0d0998007755e484a03810060015e484e0774796a1800578e02c44c676166001dd578e0484b1685800578e02c5210621660019d4855e2c4fe3f180067521380b13e1026
  | 6, 2, 14 => 0x19d380b157921429800484b11959d57a0d60015e381212c53909980057921380796a6166001212c5823259d859800774b1674e05f44c6001dd578e0724b14d9800674e02c52162d55600121380b183d9d5718007759d578e02c44c60019d578b1381217a18007755e484b1674d56001dd579211e465099800484e02c59d5780260019d484e01e60f555800775212c4655797a6
  | 6, 2, 15 => 0x1dd57921380b13c5800578e0484b16760960019d578e02c5215298006755e484b14e46560015e484e0674b1025800578e0484b16ba166001dd675212c582325800579212c46533e166001dd578e0484b124d8007759d484655789c60015e380b1675210118007759d578b1130c660015e380b16752181580057921380b17759860015e484e0676182bd800579212c5ff360266
  | 6, 3, 0 => 0x19d484e02c55e7ad8007759d578b14ac5e6000e02c521726160e1800675212c4e05f83860019d484e0774b12658007755e380b13b8ff60015e380b177521491800578e02c5214961660019d380b1635894258007759d4855e3f89c6000e02c55e485890998006755e484b17fc6760019d484e02c438785800774e02c5c9579176001dd675212c42b32580057921380b1050a16
  | 6, 3, 1 => 0x15e380b13b99d8598007755e484b16f46b6001dd380b163509709800674b11955e4858960019d380b11303805180057921380b1675be60015e484e02c6160a1800484e02c4a08583860019d484e02c5dd5a580067521578e0774ae60015e484b1674657a5800578e02c44c775c660015e484e0674b17d980057921380b13fc146001dd578e0484b16b9800484e02c438674006
  | 6, 3, 2 => 0x15e3819d2c5387d98006755e484e02c4f36001dd578e01e5c9445800484e02c55e0d6166001dd6755e380b13b9800774b11955e485c260019d578e0484b11018007755e484b106ccf60019d579211e4e04098007759d578b1380ed6001dd484e02c4ff0e18007755e380b14d5c960015e484b1774656958006755e484e07e0a96000e02c5dd57921721800774b1484e0579b56
  | 6, 3, 3 => 0x1dd578e01e44c099800578b1484e0675fa6001dd5787967521351800578e0484b1675cb60019d380b1579210a9800484e02c55e73e166001dd2c55e3817a1318007759d5788c484f56001212c59d3817d0518007755e3813d245ae60019d57921380b10518007759d2c55e3812660015e484b1674e001d800381212c52f6761660019d380795792180d800578e02c521666166
  | 6, 3, 4 => 0x15e381212c5358598007759d48479380f86001212c59d381dd5f18007759d381212c52f600121380b10e19d6798007755e484e02d01e6000e02c44c6755e8358007759d578e02c5286774e02c49874d21725c006755e2c5dd1952a60019d579212c4c6051800579212c4e065e1660019d2c5213815e7e58007759d579212c46e60015e380b16752148d800484e02c438676166
  | 6, 3, 5 => 0x15e380b1484498598007759d484b14bcc660015e2c4e033e16131800484b1578e06758160019d578e0484b17cd800774e02c58d4242660015e380b177521129800484e02c5dd5796160019d2c5213815e5dd8007759d578791944c6001dd67521380b10e1800775212c5825e8c96001dd675212c4f86098007755e2c4e0675296001dd6755e3809c131800774b1578e0438266
  | 6, 3, 6 => 0xe02c55e485dd76d800774e0484b1579ac60019d578b17fcd81318007759d579214188760019d578e04f491051800674e02c55e4841260015e484b11961665180057921380b1775a86001dd578e06d1212958007759d484b1318386001dd67521578e01fd80067521380b15798460019d578e02c539131800578e0674b14e0146001dd484e0578b12d9800579212c46509a166
  | 6, 3, 7 => 0x484b13817d8594007759d578e00fc9160019d578e02c5e612d800484b13818274e1660019d484e02c60f55580057921380b10982560019d579212c4063618007759d484c96089c6001dd674b11955e439800578e02c521718146001dd3815e4859d2a1800774e02c498485c26001dd6755e484572318006755e484b17a8646001dd67521578b12ed8007755e381212c5356
  | 6, 3, 8 => 0x6755e484a9381036001dd579212c5353198007759d578e02c44660019d57921380b1035800675212c55e3802c60019d578b1380143058007759d2c4656350960019d484e0578795a18007755e484b1194266
  | 7, 0, 0 => 0x19d579212c5dd194647001dd380b157921675c27001dd674e02c521634387001dd380b1675215795370015e484e0676162c4af70019d380b1485195795570019d484b1578e0774c87001dd674e0579212c5307001dd484e06755e2c4a670015e484e02c426776167001dd484e02c498675d370019d57921381dd2c40870019d484b1195dd57a0f70019d578e02c5dd4844e7001dd57921380b14182670019d579212c5dd195ea7
  | 7, 0, 1 => 0x19d578e0775212c53a7001dd57921380b12802670019d5792138079775f870019d578e0484b17760a70015e484b1195dd6761670015e484e07759d2c4af70015e380b17759d485c57001dd6755e484b14186570019d484e0578b1260147001dd484b1578e0324267001dd578e02c521724267001dd6755e2c491380c07001dd484b16755e380d670015e484e02c616775947001dd484b1578e06097a7001dd67521380b15796a7
  | 7, 0, 2 => 0x15e484e02c426676167001dd67521380b12603870015e484e02c59d774257001dd380b11319d579d37000007759d579214188c6001dd675212c465578c97001dd578b11959d485c97001dd675212c4e00e031700121380b17755e554267001dd380b1579214242670019d578b177521380db70015e380b177521465c67001dd67521578e06089c7001dd578e0484b1245ae70019d57921381dd2c40b70019d578b1774e03604c7
  | 7, 0, 3 => 0x15e380b167521444147001dd484e02c55e099627001dd674b11955e485097001dd6755e380b14854b70019d578e0484b14f41470019d57921774e02c4ab7001dd579211e59d381bd70015e484e02c4796761670015e484e02c6166759470019d484e02c4987760f70019d578e02c608775197001dd57921674b1280657001dd6755e380794844c700121380b15794d6761670019d578b177521381457001dd6752138079579757
  | 7, 0, 4 => 0x1dd57921381b42c4a070015e484e02c5dd67413700000674e02c55e486036001dd674b1578e04850e7001dd484e02c59d5794d7000007755e380b1725116001dd6755e381212c43f7001dd674e0578b14853470015e484b1674e0775fe7001dd57921380b1674267000006755e484e02c502600121380b17755e6759b7001dd6755e484b13807170015e484e0774b1675b370019d484b1195dd579557001dd578e02c5b4485c97
  | 7, 0, 5 => 0x121380b17759d579d07000007755e380b1130266000007755e2c59d484d46001dd674b1484c0579827001dd6755e381212c4ba7001dd6755e2c4e04845e7001dd674e0484b14f52f7001dd6755e1e521380c07001dd674e02c58d485097001dd67521578b1380cb70019d484e02c5dd578017001dd6755e484e02c47970015e484e02c5dd675947001dd6755e484793808c7001dd6755e484b1380c670019d578e0484b1244147
  | 7, 0, 6 => 0x7759d578b11944c6001dd579212c59d3806b7001dd578e0484b14f5357001dd675212c4e0578607001dd674e0484b1244387000007759d484e02c4f86001dd675212c498380c970019d380b1131dd57a0f70015e484e02c5b4676167001dd579212c4e0098e47001dd578e0484b1675cd70019d57921380b17748b7001dd380b167521444387001dd674e0484b14f4387001dd674e02c44c5783870019d5792138079774147
  | 7, 0, 7 => 0x15e380b1131dd6761670019d484b1578e0775fd7001dd484b1674e05797d70019d579212c4e03601470015e380b167521775c47001dd6755e380b14184c70019d484e02c55e775e37001dd674e02c498485097001dd579213819d2c5b470019d484e02c5dd0e03770019d484e02c5dd5783a7001dd579212c5bd674cf70019d5792138079774a97001dd578b1484e0675b770019d578e02c6084851970019d578e0484b1245f37
  | 7, 0, 8 => 0x15e484e02c5f8676167001dd578e0674b12804c70019d484b1774e0360387001dd67521578e02c4f97001dd579212c59d3801f7001dd67521380b15796d70019d484b17755e3817f70019d579212c4a9380d870015e380b177521820267001dd674b1578e03244c7001dd578e02c44c675c970019d57921381dd1e4787001dd578b1484c0674cf7001dd6755e2c547484c07001dd6755e484e02c45d700121380b16755e74c147
  | 7, 0, 9 => 0x1dd579213819d2c41e70000057921380b109814600121380b16761657a1c70019d578b1195dd486087001dd484e02c59d578237001dd578b1380c0675c970019d579211e5dd381ff70019d380b1131dd579557001dd484b1578e0608267001dd674e02c44c5790970015e380b1675217760570000077521380b174d4d6001dd484e02c438675d37001dd6755e484e02c4877001dd674b1578e06090e7001dd57921380b1675ab7
  | 7, 0, 10 => 0x19d484e02c55e83c147001dd675212c465579827001dd484e0578b1675b0700000484e02c5dd579d1600000579213807967616600000484e02c55e74e166001dd6755e48479380657001dd484e0578b16756f70015e380b14844c67616700121380b16755e5360d7001dd674b157921380cc70019d484e02c55e0e01470019d57921381dd2c5f870019d484e07755e2c5737001dd578b1484e0675417001213815e2c575676167
  | 7, 0, 11 => 0x1dd6755e380b14844c70015e484e0674b1281f670000077521380b10e0266001dd6755e380b1418ee70019d57921381dd1e5ed70019d484e02c5dd5795f7000006755e484b1194146001dd675213815e2c57570015e380b1675217751070019d579212c5ff380d870015e484e0674b1775f6700121380b16755e7761c70019d484e02c5f8579557001dd578e02c59d484187001dd674b1380c05790970015e484b1381bd676167
  | 7, 0, 12 => 0x1dd579213819d1e5a97001dd484b1380cf5794d70019d578e02c5217744b70015e484e02c59d8581470019d484e02c4387760f7001dd579212c4e033c2670019d484e02c4a957a0f7001dd578b1484e051c2670019d57921381f8774a97001dd579212c59d381bd70019d57921380b14181470015e2c521380c0676167000007759d579213807960015e484e02c48c6761670019d484b17755e380dd7000007755e484e06d0a06
  | 7, 0, 13 => 0x1dd579212c465674cf7001dd6755e2c521380eb7001dd6755e2c4654854770019d57921380b1774147001dd67521380b1418387001dd578e02c59d131a270015e380b1775214642670019d484b1578e0324147001dd6755e2c521380c070015e380b167521724147001dd6755e484e02c48c7001dd6755e2c4e04852b70015e484e02c59d0519e7000007759d484b11943860015e484b167616380de7001dd674e02c55e130477
  | 7, 0, 14 => 0x19d578b1195dd4851970019d578b1484e0775fb70019d484e02c55e554147001dd578e02c59d485257001dd6755e2c5213804570019d380b1579214241477759d380b15d55e4858d80019d484b1774e05798070015e484b17759d380de70015e484e0674b128014700121380b10e1dd6761670015e484e02c4a9676167001dd675212c4e00e0e67001dd578e0484b1675ae70019d579212c4e0050e17001dd6755e380b14852e7
  | 7, 0, 15 => 0x1dd484e0674b1280387001dd67521380b15798570019d578e02c44c7760870019d578e0484b1775f37001dd6755e381211e52c70019d57921774e02c5037001dd6755e381211e47370019d57921381dd2c4a970019d484e02c5dd5781070015e484b1674e033dfe7001dd675212c4e0324387001dd578b1675213814270019d57921380b1050b27001dd578e0675212c5367001dd380b167521724387001dd674e01e55e4858d7
  | 7, 1, 0 => 0x15e484e02c5dd0982570019d57921380b1774787001dd674b1578e06084c7001dd6755e380b1484ee70000057921380b167400600000578e02c52172616600000675212c55e3817e60019d484e02c438775557001dd484e06755e2c5707001dd674e02c521424387001dd484e0578b1675d570019d484e0578b17757270019d578e02c5dd131e67001dd6755e3813d2c4917001dd674e02c5210e12770015e484e02c5dd674287
  | 7, 1, 1 => 0x1dd579213819d1e4777001dd579212c4e0674627001dd674e02c55e4842970015e484b1674e0775ba70015e380b1775216759970019d578e02c5f8486087000006755e380b1130146001dd484e02c55e6743570019d578b1380c0776087001dd67521380795789870000057921380b12821660015e484b1381ff676167001dd6755e381212c44470019d484e02c60f7755570019d579212c5dd3800c7001dd380b16755e485177
  | 7, 1, 2 => 0x15e484e02c59d775de7001dd57921380b11e42670015e484e02c426775947001dd674e02c55e1316470019d57921380b1775f070019d380b157921775087001dd484e02c55e5342670015e484b1774e0675977001dd675212c4e0579667000007755e484e02c4ff60019d579212c5dd381ff70015e484b13806567616700121380b16755e775cf7001dd380b167521579887001dd674e0484b1579907001dd578e0484b16748f7
  | 7, 1, 3 => 0x1dd67521380b10e0b87001dd484b11959d5794d70015e484e0676162c6187001dd578e01e59d485117001dd6755e380794853d7001dd579212c465674267001dd578e02c521674497001dd578b1674e033c4c7001dd6755e2c4e051c4c70015e484e02c59d0982570000057921380b1676166001dd6755e484b1380657001dd675213815e2c4817001dd578e0484b1675357000007759d380b11303860019d57921380b1776017
  | 7, 1, 4 => 0x7759d57921380b16001dd579213819d2c4b470019d578e02c44c775197001dd674e02c5210e0337001dd6755e38079484917001dd579212c5bd380cf7001dd67521578b1380fe7001dd675213815e2c4307001dd6755e2c5211945e70019d57921380b1775ed7001dd6755e484b11e46570015e484b1195dd6759470019d57921380b14190270000057921380b16759e6001dd67521578e02c49c70019d578e02c5dd4840e7
  | 7, 1, 5 => 0x19d484b1578e06081470019d57921380b1775027001dd675212c55e194607001dd579212c59d3801b7000007759d579212c4c66001dd57921380b1675a97001dd484e02c59d0e1a07001dd674e02c58d5790970019d578e02c5dd485227001dd6755e2c547380c070015e484e0674b1776187001dd57921380b16d02670019d578e02c52182014700000775212c59d3817d6001dd484b138182675d370019d578b1774e0485467
  | 7, 1, 6 => 0x1dd675212c4e0608387001dd674e0484b15796e7001dd6755e484b11945d7000007759d578e04f49160019d579211e5dd380d870019d380b157921426037001dd6755e2c48c484c07000007755e3819d2c5386001dd579212c4e00981f70019d380b177521820387001dd57921674b16d06570019d484e0774b1579747000e02c55e4858d676167001dd578b167521724d470019d380b157921776037001dd67521380b1418f87
  | 7, 1, 7 => 0x19d578b1484e051c147001dd578e02c53d675c97001213815e2c4986761670015e484e0774b17e0267001dd57921380b10981e7001dd6755e380b14852c70000067521380b10e0146001dd6755e380b14847370015e484b167616382197001dd6752138175578987001dd484e02c55e0982370019d380b17755e4858a7001dd484e01e59d579d37001dd578e0674b148514700000578e02c5dd485c66001dd674e02c55e4858d7
  | 7, 1, 8 => 0x15e380b1131dd675947001dd578e02c5211302670019d57921774b17e06570019d578e02c521464147001dd675213815e2c4987001dd675213808c578987001dd484e0578b15d4267001dd380b11319d5794d7001dd675212c55e380317001dd578e02c44c674267001dd578e0675212c4a570015e484b1674e0776197001dd578e02c5c9485117001dd6755e484e01e4ec70015e484b1674e033c147001dd578e02c5c9675117
  | 7, 1, 9 => 0x484e02c59d57a0d6001dd484b1578e0675b970019d578e0774b14851b7001dd675212c582380c97001dd6752138079578387001dd484b1674e033c387001dd57921380b1674777001dd674b1484e051c3870015e484e0774b1675967001dd579212c4e06f4267001dd675213815e1e4757000007755e484e01e4266001dd6755e380b1130ba700000775212c55e3817a6001dd578e02c4a0485117001dd6755e380b11e44c7
  | 7, 1, 10 => 0x15e381212c4916761670015e484e02c42677414700000579212c4e033e166001dd579212c465675bd7000007759d579211e4656001dd578b1484e0300267001dd57921380b1230267000007759d4855e3809c60019d380b1775214643870019d380b1775215798b7001dd6755e2c4654844c70019d578e02c4a94851970015e380b148511676167001dd67521578b15d46570015e381212c53d6761670019d484e01e5dd57a0f7
  | 7, 1, 11 => 0x1dd6755e2c465484c07001dd6755e484b1230657001dd6755e2c5211952b7001dd578e02c521099257001dd484e02c59d5783d7001dd380b1579216758670015e484e01e5dd6761670019d57921380b10500b700121380b1579d3776167000006755e484b17fcd86001dd675212c506579827001dd578e02c59d485117001dd6755e381212c53d7001dd6755e48479381067001dd578e0674b16d04c7000006755e381212c5396
  | 7, 1, 12 => 0x1dd484e02c5d36754d7001dd6755e484e02c4bc7001dd675212c582578c970015e484e07759d2c5b2700121380b17755e555d17001dd675211e55e380c970019d380b1579217761570019d578b1484e0775447001dd578e01e59d485c970015e484e0774b12a4267001dd674b1578e04854070019d579212c465774147001dd380b1485c9579d37001dd6755e381212c4917001dd6755e484b14f4c67001dd6755e484b1380f77
  | 7, 1, 13 => 0x19d57921774b12a46570019d484e01e5dd579557001dd674e01e55e4850970019d484e07755e2c4ad70015e484e02c59d0981470015e484b1380d8676167001dd6755e484e02c4f57001dd67521381752c49870015e484b1774e0675bc7001dd5792138079674a07001dd484e02c4a0579d37001dd57921674b1380d37001dd6755e2c5213803e700121380b1676165795c700000674e02c55e4858960019d484e02c55e774377
  | 7, 1, 14 => 0x19d578e02c5dd484037001dd579213819d2c47e70019d578e0774b17e04c7001dd484b1674e057951700121380b17755e675d1700000774e02c55e485c260019d57921380b11e414700121380b1579d367616700121380b17759d5795c70015e484e02c59d6501470015e484e02c59d050137001dd674b1579213813f70019d57921774b13810470019d578e0774b14853b700121380b16755e5341470019d380b17755e4851e7
  | 7, 1, 15 => 0x15e484e02c59d8580070015e484e02c5dd099de7001dd578e02c59d484217001dd674e0578b15d44c7001dd67521380b11e438700121380b10e1dd6759470019d380b1579216358970019d484b1380d8579557001dd484e02c4386754d7001dd484e02c59d579d37001dd484e0578b1674967001dd57921381b4674a070015e484b1774e07fc267001dd484e02c4386742670019d484e0578b1775f570019d579212c5dd380d87
  | 7, 2, 0 => 0x19d484b1578e07757e70019d578e02c5dd1304b7001dd675212c55e19566700121380b1578386761670019d579212c465775ff7001dd674e0484b15788e7001dd6755e484b1380ec70000057921380b109a166001dd578b1674e06f44c7001dd579212c4e0194267000007759d578e01e44c60015e484e0674b16d0147001dd674b1484e0579937001dd6755e2c521380707001dd579212c59d194627001dd6755e484e02c4577
  | 7, 2, 1 => 0x1dd484e0674b16d03870015e484e02c4a0776167000007755e484e02c4266001dd57921380b1098b470019d578e0484b1774907001dd6755e2c4e03004c7001dd6755e380b12304c7001dd674e0484b15792f7000007759d2c55e3810e60019d484e0578b1776117001dd57921380b1418ff7001dd579212c4e0675a6700121380b157a0f6761670015e484e02c5dd6740070000057921380b18599460015e380b1485c9776167
  | 7, 2, 2 => 0x7759d579212c46560019d579212c4e07746470000057921380b1674256001dd6755e2c4e0130457001dd57921674e02c50070019d578e0484b14f53970015e484e02c5066761670019d484e02c5dd57a0f70019d579212c4e0775ea7001dd6755e2c4e0130eb70019d578e02c44c774147001dd67521380b15783870019d484e02c5dd0e1e3700000579212c465676166001dd67521380b1578757000007759d380b1635096
  | 7, 2, 3 => 0x7755e484b16f4cf6000007759d4855e2c4fe60015e484e02c5dd676167001dd675212c55e380e670019d578e01e5dd486087001212c55e380c9676167001dd6755e484e02c5067001dd6755e485063808c70019d57921380b17e01470015e380b1485c9676167000006755e380b18211960019d578e0774b12a44c70019d484e02c60f579557001dd380b157921675dc7001dd578e02c59d4845170019d578b1484e07760c7
  | 7, 2, 4 => 0x1dd675212c55e380c970015e484b1674e0774ce70015e484e0674b17749f70019d484e02c55e0515f7000007759d578b151cc06000e02c55e48509676167001dd578e02c59d485c970019d484e0578b15d41470015e484e02c5dd6759e7001dd675211e55e3818270015e380b1676164861b7000007759d484e05d4986001dd380b157921634267001dd675213815e2c42f70015e484e02c4a067616700000579212c59d381fe6
  | 7, 2, 5 => 0x1dd578b167521380d47001dd674e0578b14850d7001dd674b11955e4858d70015e380b1675217761b7001dd674e02c55e4852770019d578b1380d8486087001dd579213819d2c4a07001dd57921380b1674ff70015e484b1674e06f41470019d579212c5dd380e17000006755e484e01e41460019d484e0774b17e03870019d578e02c5211301470019d57921381f82c4a97001dd6755e380b113044700121380b157955676167
  | 7, 2, 6 => 0x1dd6755e2c4e01944c7001dd484b1674e06f4387000007759d484e01e438600121380b16755e7754c70019d579212c5dd380067001dd484e0578b1260267001dd674e02c5211303870019d578b1484e03001470019d57921380b12301470019d57921381dd2c4b27001dd6755e381212c4857001dd67521380b15d43870019d578b1774e07fc4c70019d484e02c5dd579557001dd674e02c55e485097001dd57921380b1675c07
  | 7, 2, 7 => 0x19d578e01e5dd4851970019d484b1578e07761370019d57921380b12a41470019d484e02c55e050107001dd484b16755e3817b70015e380b167616485207001dd674b1484e0300387001dd67521380b1230387001dd67521578b1260657001dd578b1484e0675ce7001dd578e02c59d130497001dd578e0674b1281387001dd579211e59d380cf700000578e02c44c676166001dd6755e1e521381477001dd484e02c59d579627
  | 7, 2, 8 => 0x774e0578b12619d485c98001dd675213815e2c4b870019d484e0578b1774977001dd57921674e02c4a47001dd674e02c52157847700000578e02c59d4860560015e380b17759d4852070019d380b14860857a0f7001dd579212c59d380e47001dd578e02c521444267001dd67521578b1260fe7001dd578e0484b14f4267001dd484e02c59d5781670019d484b1578e06097e7000007759d578e02c44c60019d484e02c438774147
  | 7, 2, 9 => 0x1dd578b11959d485117001dd6755e484b14f4657001dd578e0674b1485387001dd674e02c55e484567001dd674e02c55e484337001dd674b1484e0578bd70019d484b1774e0579587001dd67521380b1578f870019d57921381dd2c47b7000007759d484b1608c96001dd578e02c521675a27001dd578e0484b12442670019d579212c4e00500c70019d484e0774b12a43870019d578b1484e0774bf7001dd675213815e1e56a7
  | 7, 2, 10 => 0x1212c55e381826761670019d578b1774e04851c7001dd6755e484b1194bc70015e484e0674b1775b17001dd674e02c44c5798d700000579213819d2c5f66001dd6755e484b1244657001dd578b1674e04851570019d579212c4e07fc147000007755e381212c5ae600121380b16755e7760d7001dd484e02c55e675a070015e380b148608676167001dd6755e3813d484917001dd380b1579216750770015e380b177521675c67
  | 7, 2, 11 => 0x1dd578b1380cf485c97001dd380b16755e4858770019d484b1774e07fc387001dd484e0674b15797170019d579212c5ff774d87001dd57921674b13810170019d578e02c521775e670015e484b1774e03602670019d578e0484b17753970019d579212c4e0194147000006755e484e07e0a96001dd674b1484e0579797001dd6755e484e02c49570019d578e02c5dd4860870015e484b1380cf776167001dd484e02c59d0e0357
  | 7, 2, 12 => 0x1dd674e0578b12604c7001dd578e02c521098217001dd675212c55e3802b7001dd484e01e59d5794d7001dd6755e380b1484887001dd484b1578e0675d970019d484e0774b1579577001dd484e02c5d35794d7000007759d578e02c4ee6001dd5792138079674267001dd484e02c55e74c2670019d578e02c5210500e7001dd675212c55e381827001dd484b1578e06757a7001dd6755e484e01e4717001dd6755e485062c48c7
  | 7, 2, 13 => 0x15e484b1380cf676167001dd675212c55e3806d70015e2c52138147676167001dd57921380b16748a7001dd484b11959d579d370019d578e02c5210512270019d380b15792177589700000484e02c438676166001dd67521380b1578897001dd675212c4e01943870019d579212c5dd380677001dd674b1484e05793e70019d579212c465774d870015e484e01e5dd675947000006755e484e02c4146001dd579212c4a0380cf7
  | 7, 2, 14 => 0x121380b17755e83c267001dd578e02c44c675117001dd6755e380b14f44c7001dd484b1674e033d7d7001dd579212c59d380cf7001dd6755e2c521381477001dd5792138079675b470015e380b148519676167001dd484e02c55e0e0267000006755e381212c5f360019d578e0775212c4ac7000007759d484e02c4386001dd674e02c521579647001dd67521380b10e0307001dd578b1674e0485437000007759d381212c52f6
  | 7, 2, 15 => 0x1dd579213819d2c41c7001dd484e0674b1579507001dd6755e380b12444c7001dd674e0579212c49d70019d578e02c5dd4851970015e380b167521446057000007755e484b11942660000067521380b183d5560000057921380b10982560019d57921774b1380da70019d380b1775215795a70019d380b157921634147001dd579212c59d195a67001dd578b1484e0674be7000007755e381212c5356001dd380b157921425c27
  | 7, 3, 0 => 0x15e484b17759d381bb7001dd484b1578e0674c77001dd675212c465578387
  | 8, 0, 0 => 0x7759d579212c4e0195d9d579212c5dd381ff76755e484e0774b12a5d9d57921380b17741477759d578b1484e0301ddd6755e484e02c48c77755e484b1674e06f5c007759d579213807967759d578e02c521131ddd675213815e2c57576755e484e0774b17e1ddd579213819d2c5b477759d57921380b11e5d5e484e02c5dd67594777521380b16755e535ddd57921380b1674267
  | 8, 0, 1 => 0x7755e380b167521725d5e484e02c5dd6761677759d57921380b1419c007759d579212c465667521380b17755e83dddd67521380b1578387001dd57921380b10999dd484e02c59d579d376755e484b1774e0361ddd6755e381212c49177755e380b167521445ddd6755e381212c53d77759d484e0578b1261ddd674e02c55e4858d7001dd6755e484e02c580057921380b1676166
  | 8, 0, 2 => 0x6755e380b177521465ddd579212c59d380cf77759d578b1484e051dc007759d484e02c43860019d57921380b10519dd675212c55e3818276755e380b177521821c007759d578e02c44c667521380b17755e555ddd674e02c55e4850977755e484e0674b1281ddd675212c55e380c97
  | 9, 0, 0 => 0x7759d57921380b16
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 541 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_192 : ∀ i, 192 ≤ i → i < 256 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_256 : ∀ i, 256 ≤ i → i < 320 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_320 : ∀ i, 320 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_384 : ∀ i, 384 ≤ i → i < 448 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_448 : ∀ i, 448 ≤ i → i < 512 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_512 : ∀ i, 512 ≤ i → i < 541 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 29 512 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 541 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 wireD_ok_all_192)) (range_split (range_split wireD_ok_all_256 wireD_ok_all_320) (range_split wireD_ok_all_384 (range_split wireD_ok_all_448 wireD_ok_all_512))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 541 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 541 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_896 : ∀ i, 896 ≤ i → i < 905 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 896 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 905 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_768 : ∀ i, 768 ≤ i → i < 771 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 768 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 771 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78279__k10_aux

theorem PEqualNP.Outside.V_meta_78279__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030114510921856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78279__k10_aux.upper, PEqualNP.Outside.V_meta_78279__k10_aux.lower⟩
