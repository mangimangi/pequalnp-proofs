import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_122684_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b
  · simp [kept]
  · simp [kept,List.countP_cons]
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem perm_erase_two {α : Type} [DecidableEq α] {rest:List α} {a' c' : α}
    (hnd : rest.Nodup) (hne : a' ≠ c') :
    rest.Perm (kept (decide (a' ∈ rest)) a' (kept (decide (c' ∈ rest)) c' ((rest.erase a').erase c'))):=by
  refine (List.perm_ext_iff_of_nodup hnd (nodup_kept _ a' _ (nodup_kept _ c' _ ((hnd.erase a').erase c')
    ((hnd.erase a').not_mem_erase)) (by
      rw [mem_kept]; rintro (⟨_,h⟩ | h)
      · exact hne h
      · exact hnd.not_mem_erase (List.mem_of_mem_erase h)))).2 ?_
  intro x
  rw [mem_kept,mem_kept,(hnd.erase a').mem_erase_iff,hnd.mem_erase_iff]
  by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;> simp_all
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) :=
        perm_erase_two hrest_nd hne_ac
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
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
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem lower_base {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} (h : availB u d roots T = false) :
    Lower u d roots T 1:=by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht:=(availB_iff u d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p=>omega
def moveBits (tag d w:Nat):Nat :=
  ((w&&&tag) <<< d)|||((w >>> d)&&&tag) |||
    (w^^^((w&&&tag)|||(w&&&(tag <<< d))))
theorem moved (tag d i w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) (a b:Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a^^^b) = (moveBits tag d a^^^moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms:List (Nat × Nat)) (w:Nat):Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def moveOK256 (p:Nat × Nat):Bool :=
  (p.1&&&(p.1 <<< p.2)==0)&&(moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b,applyMoves ms (a&&&b) = applyMoves ms a&&&applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a|||b) = applyMoves ms a|||applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a^^^b) = applyMoves ms a^^^applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v:Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_opD (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd : applyMoves ms d2 = d1) (op a b:Nat) :
    applyMoves ms (opD d2 op a b) = opD d1 op (applyMoves ms a) (applyMoves ms b):=by
  obtain ⟨hand,hor,hxor,_,h256⟩:=applyMoves_hom ms hok
  unfold opD; split_ifs <;> simp only [andD,orD,negD,hand,hor,hxor,h256,hd]
theorem applyMoves_runD {u d Y s} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD u d Y s ws) :
    RunD u d Y s (ws.map (applyMoves ms)):=by
  obtain ⟨_,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have eop:=applyMoves_opD ms hok hd op a b
    have e1 : (opD d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opD d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves {u:Bool} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2:List Nat} (hroots : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank},NatReach u d2 roots2 p bank →
      ∃ bank',NatReach u d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail u d1 bank' (applyMoves ms v):=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail u d1 b' (applyMoves ms v)) →
      Avail u d2 b w → Avail u d1 b' (applyMoves ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : applyMoves ms v&&&d1 = applyMoves ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
    · have hve : applyMoves ms v&&&d1 = negD d1 (applyMoves ms w)&&&d1:=by
        rw [← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
      have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
      exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    obtain ⟨b',hrb',hbb⟩:=ih hrb
    have ha':=hav hbb ha; have hc':=hav hbb hc
    refine ⟨opD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b',applyMoves ms a,applyMoves ms c,op,hop,rfl,hrb',ha',hc'⟩,?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr (Or.inl ⟨opD d1 op (applyMoves ms a) (applyMoves ms c),List.mem_cons_self,by
        rw [applyMoves_opD ms hok hd]⟩)
    · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {u:Bool} {d1 d2 T1 T2 L:Nat} {roots1 roots2:List Nat}
    (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r=>availB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower u d1 roots1 T1 L) : Lower u d2 roots2 T2 L:=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r):=fun r hr =>
    (availB_iff u _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : applyMoves ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
  · have hve : applyMoves ms v&&&d1 = negD d1 T1&&&d1:=by
      rw [← hT,← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
    have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
    exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
def pairOK (d T:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&(T.testBit p.1 != T.testBit p.2)
def essOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  pairOK d T p&&roots.all (fun v=>(v==a)||(v.testBit p.1==v.testBit p.2))
theorem countP_ge_sublist (p:Nat → Bool) {xs ys:List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs,a ∈ ys) (hall : ∀ a ∈ xs,p a = true) :
    xs.length ≤ ys.countP p:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih =>
    have ⟨hna,hnd'⟩:=List.nodup_cons.1 hnd
    have ham : a ∈ ys:=hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a):=List.perm_cons_erase ham
    rw [hperm.countP_eq,List.countP_cons,hall a List.mem_cons_self]
    have ih':=ih hnd' (fun x hx=>by
      have hne : x ≠ a:=fun e=>hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx=>hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true,List.length_cons]
    omega
theorem lower_slice {u:Bool} {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB u dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower u dSub rootsSub TSub L) :
    Lower u d roots T (L + singles.length):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by
      rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail u dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff u _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail u dSub next TSub:=avail_of_eq (by
    rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essOK,pairOK,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_count {u:Bool} {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower u d roots T (singles.length - 1):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essOK,pairOK,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
theorem negD_eq_xor {d:Nat} (hd : d&&&mask256 = d) (w:Nat) :
    d^^^(w&&&d) = negD d w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have hdi:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at hdi ⊢
  cases hd' : d.testBit i <;> cases hw' : w.testBit i <;> simp_all
def availM (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  if m==0||m==d then true else
  let nm:=d^^^m
  bank.any (fun v=>v==m||v==nm)
theorem avail_of_availM {d:Nat} (hd : d&&&mask256 = d)
    {bank pool:List Nat} (hsup : ∀ v ∈ pool,Avail true d bank v ∧ v&&&d = v) {w:Nat}
    (hb : availM d pool w = true) : Avail true d bank w:=by
  unfold availM at hb; dsimp only at hb
  split at hb
  · rename_i hc
    simp only [Bool.or_eq_true,beq_iff_eq] at hc
    exact Or.inl hc
  · rw [List.any_eq_true] at hb
    obtain ⟨v,hv,he⟩:=hb
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    obtain ⟨hav,hvm⟩:=hsup v hv
    rcases he with rfl | hnm
    · exact avail_of_eq hvm hav
    · have hneg:=avail_neg hd hav
      have he1 : negD d v&&&d = w&&&d:=by
        rw [← negD_mask,hvm,hnm,negD_eq_xor hd,negD_invol hd,Nat.and_assoc,Nat.and_self]
      exact avail_of_eq he1 hneg
def stepOp (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB true g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availM d st.2 om then st
    else if availM d st.2 g.2.1&&availM d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem stepOp_sound {d:Nat} (hd : d&&&mask256 = d) {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach true d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail true d bank v ∧ v&&&d = v) :
    ∃ bank',NatReach true d roots (stepOp d st g).1 bank' ∧ ∀ v ∈ (stepOp d st g).2,Avail true d bank' v ∧ v&&&d = v:=by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availM hd hsup hab.1
        have hb:=avail_of_availM hd hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩),opD_mask_self d g.1 g.2.1 g.2.2⟩
        · exact ⟨avail_cons _ _ (hsup v hv).1,(hsup v hv).2⟩
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {d:Nat} (hd : d&&&mask256 = d) {roots:List Nat}
    (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach true d roots st.1 bank → (∀ v ∈ st.2,Avail true d bank v ∧ v&&&d = v) →
      ∃ bank',NatReach true d roots (runOps d st ops).1 bank' ∧ ∀ v ∈ (runOps d st ops).2,Avail true d bank' v ∧ v&&&d = v:=by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound hd st g hr hsup
    exact ih (stepOp d st g) bank1 hr1 hsup1
def checkPool (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availM dSub st.2)
def checkPoolG (dSub LSub s:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat) (ws:List Nat):Bool :=
  let c:=ws.countP (isConstB dSub)
  if decide (s + st.1 < LSub + c) then
    let st':=stepOp dSub st g
    decide (s + st'.1 < LSub + c)&&ws.all (availM dSub st'.2)
  else false
theorem checkPool_sound {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower true dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach true dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail true dSub bank v ∧ v&&&dSub = v)
    (hchk : checkPool dSub LSub s st ws = true) :
    ¬ RunD true d (T&&&d) s ws:=by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail true dSub bank w:=fun w hw =>
    avail_of_availM hdSub hsb (List.all_eq_true.1 hall w hw)
  have hnc' : ¬ IsConst dSub (T&&&d):=by
    intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hnc' hrun hrb hws_av
  have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
  omega
def subValidB (d dSub T TSub:Nat):Bool :=
  (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub)&&!(isConstB dSub TSub)
theorem cpcs {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower true dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPoolG dSub LSub s (runOps dSub (0,rootsSub.map (·&&&dSub)) ops) g ws = true) :
    ¬ RunD true d (T&&&d) s ws:=by
  unfold checkPoolG at hchk; dsimp only at hchk
  split at hchk
  · simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
    have hsup0 : ∀ v ∈ rootsSub.map (·&&&dSub),Avail true dSub rootsSub v ∧ v&&&dSub = v:=by
      intro v hv'; obtain ⟨r,hr,rfl⟩:=List.mem_map.1 hv'
      exact ⟨Or.inr (Or.inl ⟨r,hr,by rw [Nat.and_assoc,Nat.and_self]⟩),by rw [Nat.and_assoc,Nat.and_self]⟩
    obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound hv.1.1.1 ops (0,rootsSub.map (·&&&dSub)) rootsSub rfl hsup0
    obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound hv.1.1.1 _ g hr1 hsup1
    exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
  · contradiction
theorem checkRootSub_sound {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower true dSub rootsSub TSub LSub)
    (hchk : checkPool dSub LSub s (0,rootsSub.map (·&&&dSub)) ws = true) :
    ¬ RunD true d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub.map (·&&&dSub),Avail true dSub rootsSub v ∧ v&&&dSub = v:=by
    intro v hv'; obtain ⟨r,hr,rfl⟩:=List.mem_map.1 hv'
    exact ⟨Or.inr (Or.inl ⟨r,hr,by rw [Nat.and_assoc,Nat.and_self]⟩),by rw [Nat.and_assoc,Nat.and_self]⟩
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub.map (·&&&dSub)) rootsSub rfl hsup0 hchk
def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def unorientedCov (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&((T&&&d).testBit p.1 != (T&&&d).testBit p.2)) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,bne_iff_ne] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1 hp.1.2 hall
  exact hp.2 heq
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i:Nat):Nat :=
  (T >>> (w * i))&&&(if w==6 then 63 else if w==11 then 2047 else if w==13 then 8191 else if w==14 then 16383 else if w==19 then 524287 else if w==20 then 1048575 else if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let r:=(w^^^seed) % 1048573
  (r * r + r) % 1048573
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&1048575
def found (S:Nat → Nat → List Nat) (N:Nat → Nat) (idx:Nat → List Nat → Nat)
    (s:Nat) (zs:List Nat):Bool :=
  decide (idx s zs < N s)&&zs.isPerm (S s (idx s zs))
def foundH (S:Nat → Nat → List Nat) (N:Nat → Nat) (htAt:Nat → Nat → Nat)
    (idxH:Nat → Nat → Nat) (s h:Nat) (zs:List Nat):Bool :=
  let i:=idxH s h
  decide (i < N s)&&(htAt s i==h)&&zs.isPerm (S s i)
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def mkWire (dictB:Nat → Nat → Nat) (ndict dw dmask i:Nat):Nat :=
  if i < ndict then (dictB (i / 256) (i / 16 % 16) >>> (dw * (i % 16)))&&&dmask else 0
def addP (pm i d L:Nat) (rs:List Nat) (ops:List (Nat × Nat × Nat)):List (Nat × Nat × (Nat × List Nat)) :=
  if pm.testBit i then [(d,L,runOps d (0,rs.map (·&&&d)) ops)] else []
theorem mem_addP {pm i d L rs ops e} (h : e ∈ addP pm i d L rs ops) :
    pm.testBit i = true ∧ e = (d,L,runOps d (0,rs.map (·&&&d)) ops):=by
  unfold addP at h; split at h
  · rename_i ht; exact ⟨ht,List.mem_singleton.1 h⟩
  · simp at h
def isoOK (ms:List (Nat × Nat)) (d1 d2 T1 T2:Nat) (r1 r2:List Nat):Bool :=
  ms.all moveOK256&&(d1&&&mask256==d1)&&(applyMoves ms d2==d1) &&
    (applyMoves ms T2==T1)&&r2.all (fun r=>availB true d1 r1 (applyMoves ms r))
theorem lower_iso_b {d1 d2 T1 T2 L:Nat} {r1 r2:List Nat}
    (ms:List (Nat × Nat)) (h : isoOK ms d1 d2 T1 T2 r1 r2 = true)
    (h1 : Lower true d1 r1 T1 L) : Lower true d2 r2 T2 L:=by
  simp only [isoOK,Bool.and_eq_true,beq_iff_eq] at h
  exact lower_iso ms h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 h1
def sliceOK (d dSub T TSub:Nat) (r rSub:List Nat) (singles:List (Nat × Nat × Nat)):Bool :=
  (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&r.all (fun x=>!x.testBit 0) &&
    (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub) &&
    !(isConstB d T)&&!(isConstB dSub TSub)&&r.all (availB true dSub rSub) &&
    decide (singles.map Prod.fst).Nodup &&
    singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (r.map (·&&&d)) e.1 e.2)
theorem lower_slice_b {d dSub T TSub L:Nat} {r rSub:List Nat}
    (singles:List (Nat × Nat × Nat))
    (h : sliceOK d dSub T TSub r rSub singles = true)
    (hprior : Lower true dSub rSub TSub L) : Lower true d r T (L + singles.length):=by
  simp only [sliceOK,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at h
  exact lower_slice h.1.1.1.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.1.1.2
    h.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2
    h.1.1.1.2 h.1.1.2 singles h.1.2 h.2 hprior
def essOKB (d T:Nat) (r:List Nat) (singles:List (Nat × Nat × Nat)):Bool :=
  (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&r.all (fun x=>!x.testBit 0) &&
    !(isConstB d T)&&decide (singles.map Prod.fst).Nodup &&
    singles.all (fun e=>essOK d (T&&&d) (r.map (·&&&d)) e.1 e.2)
theorem lower_ess_b {d T:Nat} {r:List Nat}
    (singles:List (Nat × Nat × Nat)) (h : essOKB d T r singles = true) :
    Lower true d r T (singles.length - 1):=by
  simp only [essOKB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at h
  exact lower_ess_count h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 singles h.1.2 h.2
def mkReadSt (wireAt:Nat → Nat) (stPool:Nat → Nat) (idw:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,p=>wireAt (fld (stPool (p / 128)) idw (p % 128)) :: mkReadSt wireAt stPool idw n (p + 1)
def mkSS (wireAt:Nat → Nat) (stPool:Nat → Nat) (stOffB:Nat → Nat → Nat) (idw offw s j:Nat):List Nat :=
  let v:=fld (stOffB s (j / 64)) offw (j % 64)
  mkReadSt wireAt stPool idw (v&&&15) (v >>> 4)
def mkReadOps (wireAt:Nat → Nat) (opPool:Nat → Nat) (opw idw idm:Nat):Nat → Nat → List (Nat × Nat × Nat)
  | 0,_=>[]
  | n + 1,p =>
    let code:=fld (opPool (p / 64)) opw (p % 64)
    (code&&&3,wireAt ((code >>> 2)&&&idm),wireAt ((code >>> (2 + idw))&&&idm)) ::
      mkReadOps wireAt opPool opw idw idm n (p + 1)
def mkPO (wireAt:Nat → Nat) (opPool:Nat → Nat) (opOffB:Nat → Nat → Nat) (opw idw idm ooffw s j:Nat):List (Nat × Nat × Nat) :=
  let v:=fld (opOffB s (j / 64)) ooffw (j % 64)
  mkReadOps wireAt opPool opw idw idm (v&&&15) (v >>> 4)
def bar (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov true dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov true dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz))
    | p :: ps =>
      !(nextD_cov true dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !((p :: ps).any fun e=>checkPoolG e.1 e.2.1 s e.2.2 g zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {u:Bool} {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&roots.all (fun r=>!r.testBit 0) &&
             !(isConstB d T)&&decide ((roots.map (·&&&d)).Nodup) &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&((T&&&d).testBit p.1 != (T&&&d).testBit p.2)) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → unorientedCov pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD u d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower u d roots T L:=by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at hinit
  obtain ⟨⟨⟨⟨⟨⟨hd,hd0⟩,hT0⟩,hR0⟩,hncb⟩,hnd_xs'⟩,hpairs⟩:=hinit
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=unorientedCov_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem barP_eq (dm Y mp:Nat) (SD S N htAt idxH ori seed mkPools s i) :
    barP dm Y mp SD S N htAt idxH ori seed mkPools s i =
      bar dm Y mp SD S N htAt idxH ori seed
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s' - 1) e.2.2 g zs) s i:=by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD true dm (T&&&dm) v ys → RunD true dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD true dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar dm (T&&&dm) mp SD S N htAt idxH ori seed mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD true dm (T&&&dm) s (S s i):=by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb:=hc s hs i hi
    cases s with
    | zero=>simp [bar,zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (g:Nat × Nat × Nat) (zs:List Nat) :=
        coversP true pairs zs&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD true dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq true hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD true (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(mkCut (s + 1) i g zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(foundH S N htAt idxH s h cz)))) = F:=by
        funext g zs
        have hfst : (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pickMin (seed:Nat) (orig:List Nat):List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (applyMoves ms)
    let h:=hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {u:Bool} {dm Y v} (seed:Nat) (orig:List Nat) (h0 : RunD u dm Y v orig) :
    ∀ (syms:List (List (Nat × Nat))) (best:List Nat) (bestH:Nat),
      syms.all (fun ms=>ms.all moveOK256&&(applyMoves ms dm==dm)&&(applyMoves ms Y==Y)) = true →
      RunD u dm Y v best →
      RunD u dm Y v (pickMin seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w:List Nat) (g : Gate):Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs:List Gate) (w:List Nat):List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i=>(w.map (·.testBit r)).getD i false):=by
  have hm : mask256.testBit r = true:=by simp [mask256_bit,hr]
  have hgd : ∀ i,(w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r:=by
    intro i; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? with | none=>simp | some v=>rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.all_cons,id_eq,andD,Nat.testBit_and,Nat.testBit_and,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.any_cons,id_eq,orD,Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    cases g.inputs with
    | nil=>simp [hm]
    | cons i l=>simp only [List.map_cons,List.headD_cons,negD,Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Bool.xor_true,hgd]
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def isNotGate (g : Gate):Bool:=match g.op with | .not=>true | _=>false
theorem execN_reach (u:Bool) (gs:List Gate) (roots:List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs,isNotGate g = false) :
    ∀ (p:Nat) (w bank:List Nat),NatReach u mask256 roots p bank →
      (∀ v ∈ w,Avail u mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.countP (fun g=>!isNotGate g) ∧ NatReach u mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail u mask256 bank' v:=by
  have hm256 : mask256&&&mask256 = mask256:=Nat.and_self _
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by simp,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail u mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReach u mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail u mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail u mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 0 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,0,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by simp [opD,andD,Nat.and_assoc,Nat.and_self]⟩)
        · rw [hgi] at hlen; simp at hlen
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 1 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,1,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [opD,orD]; cases mask256.testBit r <;> simp⟩)
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have hbad:=hmono rfl g List.mem_cons_self
          simp [isNotGate,h] at hbad
        | true =>
          have hn : (!isNotGate g) = false:=by simp [isNotGate,h]
          rw [hn]; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
          rcases hgi : g.inputs with _ | ⟨i,l⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]
                exact avail_neg hm256 (hav_gd i)⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg'=>hmono hu g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    cases hb : !isNotGate g <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hp1 ⊢ <;>
      exact ⟨p2,bank2,by omega,hr2,hsup2⟩
def xs256:List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def pt8 (r:Nat) : Fin 8 → Bool:=fun i=>r.testBit i.val
theorem xs256_bits : ∀ r : Fin 256,xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val):=by
  decide +kernel
theorem countP_not_lt {gs:List Gate} {g : Gate} (hg : g ∈ gs) (hn : isNotGate g = true) :
    gs.countP (fun x=>!isNotGate x) + 1 ≤ gs.length:=by
  induction gs with
  | nil=>simp at hg
  | cons x xs ih =>
    rw [List.countP_cons,List.length_cons]
    rcases List.mem_cons.1 hg with rfl | hxs
    · simp only [hn,Bool.not_true,Bool.false_eq_true,ite_false]
      have:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=xs); omega
    · have:=ih hxs; cases hb : !isNotGate x <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] <;> omega
def dom_18 : Nat := 0x50005
def goal_18 : Nat := 0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 4 0]
def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffeeeecccc0000ffffeeeecccc0000ffffeeeecccc0000ffffeeeecccc0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_33 : Nat := 0x300000003
def goal_33 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000
def roots_33 : List Nat := [xs256.getD 0 0, xs256.getD 5 0]
def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xeeeeeeee00000000eeeeeeee00000000eeeeeeee00000000eeeeeeee00000000
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]
def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xeeeeeeeeaa00aa00eeeeeeeeaa00aa00eeeeeeeeaa00aa00eeeeeeeeaa00aa00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffaaaaaa00aa00ffffaaaaaa00aa00ffffaaaaaa00aa00ffffaaaaaa00aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffeeeeeeccaa00ffffeeeeeeccaa00ffffeeeeeeccaa00ffffeeeeeeccaa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffffccffffffcceeccaa00eeccaa00ffffffccffffffcceeccaa00eeccaa00
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
def dom_75 : Nat := 0xf0f0000000000000f0f
def goal_75 : Nat := 0xffccffccffccffccaa00aa00aa00aa00ffccffccffccffccaa00aa00aa00aa00
def roots_75 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]
def dom_99 : Nat := 0xf0000000f0000000f0000000f
def goal_99 : Nat := 0xeeeeeeeecccccccceeeeeeee00000000eeeeeeeecccccccceeeeeeee00000000
def roots_99 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_105 : Nat := 0x303000003030000030300000303
def goal_105 : Nat := 0xffaaffaaff00ff00aaaaaaaaaa00aa00ffaaffaaff00ff00aaaaaaaaaa00aa00
def roots_105 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffccffccffccffcccccccccc00000000ffccffccffccffcccccccccc00000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffeeffeeffccffcceeeeeeeeaa00aa00ffeeffeeffccffcceeeeeeeeaa00aa00
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffffccccffffcccccccc0000ffffccccffffccccffffcccccccc0000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffaaaaffff0000ffffaaaa00000000ffffaaaaffff0000ffffaaaa00000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_82 : Nat := 0x500050000000000050005
def goal_82 : Nat := 0xffffccccffffcccccccc0000cccc0000ffffccccffffcccccccc0000cccc0000
def roots_82 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]
def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffeeeeffffccccffffeeeecccc0000ffffeeeeffffccccffffeeeecccc0000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaffffff00ffffaaaaaa00aa00ffffffaaffffff00ffffaaaaaa00aa00
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffffccffffcccccccc0000ffffffccffffffccffffcccccccc0000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffffccffffffcccccc0000cccc0000ffffffccffffffcccccc0000cccc0000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
def dom_89 : Nat := 0x30303030000000003030303
def goal_89 : Nat := 0xffffff00ffffff00aa00aa00aa00aa00ffffff00ffffff00aa00aa00aa00aa00
def roots_89 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ffff000000000000ffffff00ffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffeeffffffccffffeeeeeeccaa00ffffffeeffffffccffffeeeeeeccaa00
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
def dom_146 : Nat := 0x5000500000000000000000000000000050005
def goal_146 : Nat := 0xffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000
def roots_146 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 7 0]
def dom_162 : Nat := 0x50000000500000000000000000000000500000005
def goal_162 : Nat := 0xffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
def roots_162 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_176 : Nat := 0x100010001000100000000000000000001000100010001
def goal_176 : Nat := 0xffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000
def roots_176 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_178 : Nat := 0x500050005000500000000000000000005000500050005
def goal_178 : Nat := 0xffffffffffffccccffffffffffffccccffffcccccccc0000ffffcccccccc0000
def roots_178 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_179 : Nat := 0xf000f000f000f0000000000000000000f000f000f000f
def goal_179 : Nat := 0xffffffffffffeeeeffffffffffffeeeeffffeeeecccc0000ffffeeeecccc0000
def roots_179 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_155 : Nat := 0xf0f0f0f0000000000000000000000000f0f0f0f
def goal_155 : Nat := 0xffffeeeeffffeeeeffffeeeeffffeeeeeeccaa00eeccaa00eeccaa00eeccaa00
def roots_155 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 7 0]
def dom_171 : Nat := 0xf0f00000f0f000000000000000000000f0f00000f0f
def goal_171 : Nat := 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeaa00aa00eeeeeeeeaa00aa00
def roots_171 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_185 : Nat := 0x30303030303030300000000000000000303030303030303
def goal_185 : Nat := 0xffffffffffffaaaaffffffffffffaaaaffffaaaaaa00aa00ffffaaaaaa00aa00
def roots_185 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_147 : Nat := 0xf000f000000000000000000000000000f000f
def goal_147 : Nat := 0xffffeeeeffffeeeeffffeeeeffffeeeecccc0000cccc0000cccc0000cccc0000
def roots_147 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 7 0]
def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffffcfcfcfc0000fffffcfcfcfc0000fffffcfcfcfc0000fffffcfcfcfc0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_163 : Nat := 0xf0000000f00000000000000000000000f0000000f
def goal_163 : Nat := 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeee00000000eeeeeeee00000000
def roots_163 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_169 : Nat := 0x3030000030300000000000000000000030300000303
def goal_169 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def roots_169 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_177 : Nat := 0x300030003000300000000000000000003000300030003
def goal_177 : Nat := 0xffffffffffffaaaaffffffffffffaaaaffffaaaa00000000ffffaaaa00000000
def roots_177 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_139 : Nat := 0xf0f00000000000000000000000000000f0f
def goal_139 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaa00aa00aa00aa00aa00aa00aa00aa00
def roots_139 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 7 0]
def dom_153 : Nat := 0x303030300000000000000000000000003030303
def goal_153 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaaaa00aa00aa00aa00aa00aa00aa00aa00
def roots_153 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 7 0]
def dom_161 : Nat := 0x30000000300000000000000000000000300000003
def goal_161 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000
def roots_161 : List Nat := [xs256.getD 0 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_187 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f
def goal_187 : Nat := 0xffffffffffffeeeeffffffffffffeeeeffffeeeeeeccaa00ffffeeeeeeccaa00
def roots_187 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 7 0]
def dom_195 : Nat := 0xf000000000000000f000000000000000f000000000000000f
def goal_195 : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeeecccccccccccccccc0000000000000000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_225 : Nat := 0x300000003000000030000000300000003000000030000000300000003
def goal_225 : Nat := 0xffffffffffffffffffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000
def roots_225 : List Nat := [xs256.getD 0 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_226 : Nat := 0x500000005000000050000000500000005000000050000000500000005
def goal_226 : Nat := 0xffffffffffffffffffffffffcccccccccccccccccccccccccccccccc00000000
def roots_226 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_227 : Nat := 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f
def goal_227 : Nat := 0xffffffffffffffffffffffffeeeeeeeeeeeeeeeecccccccceeeeeeee00000000
def roots_227 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_234 : Nat := 0x50500000505000005050000050500000505000005050000050500000505
def goal_234 : Nat := 0xffffffffffffffffffffffffccccccccffccffccffccffcccccccccc00000000
def roots_234 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_194 : Nat := 0x5000000000000000500000000000000050000000000000005
def goal_194 : Nat := 0xffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000
def roots_194 : List Nat := [xs256.getD 1 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_203 : Nat := 0xf0f0000000000000f0f0000000000000f0f0000000000000f0f
def goal_203 : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeeeffccffccffccffccaa00aa00aa00aa00
def roots_203 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_233 : Nat := 0x30300000303000003030000030300000303000003030000030300000303
def goal_233 : Nat := 0xffffffffffffffffffffffffaaaaaaaaffaaffaaff00ff00aaaaaaaaaa00aa00
def roots_233 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_202 : Nat := 0x505000000000000050500000000000005050000000000000505
def goal_202 : Nat := 0xffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000
def roots_202 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_232 : Nat := 0x10100000101000001010000010100000101000001010000010100000101
def goal_232 : Nat := 0xffffffffffffffffffffffff00000000ff00ff00ff00ff000000000000000000
def roots_232 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_235 : Nat := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f
def goal_235 : Nat := 0xffffffffffffffffffffffffeeeeeeeeffeeffeeffccffcceeeeeeeeaa00aa00
def roots_235 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_210 : Nat := 0x50005000000000005000500000000000500050000000000050005
def goal_210 : Nat := 0xffffffffffffffffffffccccffffccccffffccccffffcccccccc0000cccc0000
def roots_210 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_211 : Nat := 0xf000f00000000000f000f00000000000f000f00000000000f000f
def goal_211 : Nat := 0xffffffffffffffffffffeeeeffffeeeeffffccccffffcccccccc0000cccc0000
def roots_211 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_242 : Nat := 0x5000500050005000500050005000500050005000500050005000500050005
def goal_242 : Nat := 0xffffffffffffffffffffffffffffccccffffccccffffccccffffcccccccc0000
def roots_242 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_241 : Nat := 0x3000300030003000300030003000300030003000300030003000300030003
def goal_241 : Nat := 0xffffffffffffffffffffffffffffaaaaffffaaaaffff0000ffffaaaa00000000
def roots_241 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_240 : Nat := 0x1000100010001000100010001000100010001000100010001000100010001
def goal_240 : Nat := 0xffffffffffffffffffffffffffff0000ffff0000ffff0000ffff000000000000
def roots_240 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_243 : Nat := 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
def goal_243 : Nat := 0xffffffffffffffffffffffffffffeeeeffffeeeeffffccccffffeeeecccc0000
def roots_243 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_249 : Nat := 0x303030303030303030303030303030303030303030303030303030303030303
def goal_249 : Nat := 0xffffffffffffffffffffffffffffaaaaffffffaaffffff00ffffaaaaaa00aa00
def roots_249 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_218 : Nat := 0x5050505000000000505050500000000050505050000000005050505
def goal_218 : Nat := 0xffffffffffffffffffffccccffffccccffffffccffffffcccccc0000cccc0000
def roots_218 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_248 : Nat := 0x101010101010101010101010101010101010101010101010101010101010101
def goal_248 : Nat := 0xffffffffffffffffffffffffffff0000ffffff00ffffff00ffff000000000000
def roots_248 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_250 : Nat := 0x505050505050505050505050505050505050505050505050505050505050505
def goal_250 : Nat := 0xffffffffffffffffffffffffffffccccffffffccffffffccffffcccccccc0000
def roots_250 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_251 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_251 : Nat := 0xffffffffffffffffffffffffffffeeeeffffffeeffffffccffffeeeeeeccaa00
def roots_251 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
def dom_255 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def goal_255 : Nat := 0xfffffffffffffffffffffffffffffefefffffffefffffffcfffffefefefcaa00
def roots_255 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0, xs256.getD 7 0]
theorem lowS_18:Lower true dom_18 roots_18 goal_18 1:=lower_base (by decide +kernel)
namespace S_50
def pG:List (Nat×Nat):=[(2,18),(2,34),(16,18),(16,48),(32,34),(32,48)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3f
def xsM:=roots_50.map (·&&&dom_50)
def gM:=goal_50&&&dom_50
def NN:Nat→Nat
|2=>1
|3=>1
|_=>0
def HT:Nat→Nat→Nat
|2,0=>0xe0b89
|3,0=>0xe0b89
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0x140014000000028000000280004000400040004
|_,_=>0
def sP:Nat→Nat
|0=>0x924
|_=>0
def sO:Nat→Nat→Nat
|2,0=>3
|3,0=>0x33
|_,_=>0
def wAt:=mkWire dB 3 51 0x7ffffffffffff
def SS:=mkSS wAt sP sO 2 6
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 3 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def PO (_ _:Nat):List (Nat×Nat×Nat):=[]
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_50 gM s ys:=by simp [mkCut] at h
def cutRoot (_:Nat) (_:List Nat):Bool:=false
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_50 gM v ys:=by simp [cutRoot] at h
def symsG:List (List (Nat×Nat)):=[[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)],[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_50==dom_50)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_50 gM v ys):RunD true dom_50 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_50 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 2 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 3 i = true) := by
  refine ⟨?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 2) 1 0 = true)
  · exact span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := zall.1
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := zall.2
theorem checked (s:Nat) (hs:s≤3):∀ i<NN s,bar dom_50 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z2_0 i (Nat.zero_le i) hi
  · exact z3_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 2 2=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤3) (h:RunD true dom_50 gM s xsM):False:=by
  have hmin:2≤s:=by have hl:=run_len h;change 3≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_50 roots_50 goal_50 4:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_50
theorem lowS_50:Lower true dom_50 roots_50 goal_50 4:=S_50.noCircuit
theorem lowS_51:Lower true dom_51 roots_51 goal_51 5:=lower_slice_b [(0xa000a000a000a,32,33)] (by decide +kernel) lowS_50
theorem lowS_33:Lower true dom_33 roots_33 goal_33 1:=lower_base (by decide +kernel)
theorem lowS_35:Lower true dom_35 roots_35 goal_35 2:=lower_slice_b [(0xc0000000c,32,34)] (by decide +kernel) lowS_33
namespace S_43
def pG:List (Nat×Nat):=[(1,9),(1,33),(2,34),(3,11),(3,35),(8,9),(10,11),(10,42),(32,33),(32,34),(40,41),(40,42)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfff
def xsM:=roots_43.map (·&&&dom_43)
def gM:=goal_43&&&dom_43
def NN:Nat→Nat
|3=>1
|_=>0
def HT:Nat→Nat→Nat
|3,0=>0xd70c9
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
|_,_=>0
def sP:Nat→Nat
|0=>0xe4
|_=>0
def sO:Nat→Nat→Nat
|3,0=>4
|_,_=>0
def wAt:=mkWire dB 4 44 0xfffffffffff
def SS:=mkSS wAt sP sO 2 3
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 3 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def PO (_ _:Nat):List (Nat×Nat×Nat):=[]
def mkPools (_ _:Nat):List (Nat×Nat×(Nat×List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat×Nat×Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_43 gM s ys:=by simp [mkCut] at h
def cutRoot (_:Nat) (_:List Nat):Bool:=false
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_43 gM v ys:=by simp [cutRoot] at h
def symsG:List (List (Nat×Nat)):=[[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_43==dom_43)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_43 gM v ys):RunD true dom_43 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_43 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 3 i = true) := by
  exact span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := zall
theorem checked (s:Nat) (hs:s≤3):∀ i<NN s,bar dom_43 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 1 3=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤3) (h:RunD true dom_43 gM s xsM):False:=by
  have hmin:3≤s:=by have hl:=run_len h;change 4≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_43 roots_43 goal_43 4:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_43
theorem lowS_43:Lower true dom_43 roots_43 goal_43 4:=S_43.noCircuit
def isoMvS_57:List (Nat×Nat):=[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_57:Lower true dom_57 roots_57 goal_57 4:=lower_iso_b isoMvS_57 (by decide +kernel) lowS_43
namespace S_59
def pG:List (Nat×Nat):=[(1,9),(1,33),(2,18),(2,34),(3,11),(3,19),(3,35),(8,9),(10,11),(10,26),(10,42),(16,18),(16,48),(17,19),(17,25),(17,49),(24,25),(24,26),(24,56),(32,33),(32,34),(32,48),(40,41),(40,42),(40,56)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x1ffffff
def xsM:=roots_59.map (·&&&dom_59)
def gM:=goal_59&&&dom_59
def NN:Nat→Nat
|4=>4
|5=>4
|6=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0xbcdf2721ff57bc1427ff
|5,0=>0xad15aa67bb567fd3f5cc
|6,0=>0x9abd7
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f0c0c0f0f0c0cf0f0f0f0c0c0c0c303030300000000f0f0f0f0f000f005050505050005000000f0f00000c0cf0f00000f0f0000f030f030f000f00f000f000f000f00a0a0a0a0a0a0a0af0f0f0f00000000c0c0c0c0c0c0c0cf0f00000c0c0000
|_,_=>0
def sP:Nat→Nat
|0=>0x2641324361c6132964321b64321a61298432176321543210
|_=>0
def sO:Nat→Nat→Nat
|4,0=>0x3d4a515405
|5,0=>0x95a0569946
|6,0=>0x2b5
|_,_=>0
def wAt:=mkWire dB 13 60 0xfffffffffffffff
def SS:=mkSS wAt sP sO 4 10
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x614912148793c914a487
|_=>0
def oO:Nat→Nat→Nat
|4,0=>0x22200200
|5,0=>0x71615141
|6,0=>0x80
|_,_=>0
def PO:=mkPO wAt oP oO 10 4 15 8
def pmP:Nat→Nat
|0=>0xf985420
|_=>0
def pmB:Nat→Nat→Nat
|4,0=>0x820
|5,0=>0x353
|6,0=>6
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 3 (j%128);fld (pmP (k/32)) 4 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_51 5 roots_51 ops++addP pm 1 dom_43 4 roots_43 ops++addP pm 2 dom_57 4 roots_57 ops++addP pm 3 dom_50 4 roots_50 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_59 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_51 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_43 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_57 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_50 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_51 5 s (0,roots_51.map (·&&&dom_51)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_59 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_51 h
def symsG:List (List (Nat×Nat)):=[[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_59==dom_59)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_59 gM v ys):RunD true dom_59 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_59 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 4 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 4 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 6 i = true) := by
  refine ⟨?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 4 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 4 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := zall.2.2
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_59 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 4=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD true dom_59 gM s xsM):False:=by
  have hmin:4≤s:=by have hl:=run_len h;change 5≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_59 roots_59 goal_59 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_59
theorem lowS_59:Lower true dom_59 roots_59 goal_59 7:=S_59.noCircuit
def isoMvS_91:List (Nat×Nat):=[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_91:Lower true dom_91 roots_91 goal_91 7:=lower_iso_b isoMvS_91 (by decide +kernel) lowS_59
def isoMvS_75:List (Nat×Nat):=[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_75:Lower true dom_75 roots_75 goal_75 4:=lower_iso_b isoMvS_75 (by decide +kernel) lowS_43
def isoMvS_99:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)]
theorem lowS_99:Lower true dom_99 roots_99 goal_99 4:=lower_iso_b isoMvS_99 (by decide +kernel) lowS_43
def isoMvS_105:List (Nat×Nat):=[(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_105:Lower true dom_105 roots_105 goal_105 4:=lower_iso_b isoMvS_105 (by decide +kernel) lowS_43
def isoMvS_106:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_106:Lower true dom_106 roots_106 goal_106 4:=lower_iso_b isoMvS_106 (by decide +kernel) lowS_43
namespace S_107
def pG:List (Nat×Nat):=[(1,9),(1,33),(2,34),(2,66),(3,11),(3,35),(3,67),(8,9),(8,72),(10,11),(10,42),(10,74),(32,33),(32,34),(40,41),(40,42),(40,104),(64,66),(64,72),(65,67),(65,73),(65,97),(96,97),(96,98),(96,104)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x1ffffff
def xsM:=roots_107.map (·&&&dom_107)
def gM:=goal_107&&&dom_107
def NN:Nat→Nat
|4=>2
|5=>3
|6=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0x6d11435da6
|5,0=>0xb40cf18b4d04510
|6,0=>0xb40cf
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f00000f0f00000f0f00000000f0f00000f0f00000f0000000f00f0c00000f0c00000f0c00000f0cc0c00000c0c00000c0c00000c0c0000000000000000f0c00000f0ca0a00000a0a00000a0a00000a0af0000000f0000000f0000000f00f0f0000000000000f0f00000000f0f00000f0f0000000000000000c0c00000c0c00000c0c00000000
|_,_=>0
def sP:Nat→Nat
|0=>0x12364123646421384123674236543210
|_=>0
def sO:Nat→Nat→Nat
|4,0=>0xaa05
|5,0=>0x5960ca6
|6,0=>0x1b5
|_,_=>0
def wAt:=mkWire dB 10 108 0xfffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 4 9
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x134d9
|_=>0
def oO:Nat→Nat→Nat
|5,0=>0x20441
|6,0=>0x20
|_,_=>0
def PO:=mkPO wAt oP oO 10 4 15 6
def pmP:Nat→Nat
|0=>0xf9020
|_=>0
def pmB:Nat→Nat→Nat
|5,0=>6
|6,0=>3
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 2 (j%128);fld (pmP (k/32)) 5 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_43 4 roots_43 ops++addP pm 1 dom_75 4 roots_75 ops++addP pm 2 dom_99 4 roots_99 ops++addP pm 3 dom_105 4 roots_105 ops++addP pm 4 dom_106 4 roots_106 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_107 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_43 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_75 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_99 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_105 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_106 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_43 4 s (0,roots_43.map (·&&&dom_43)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_107 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_43 h
def symsG:List (List (Nat×Nat)):=[[(0xcccccccccccccccc0000000000000000cccccccccccccccc,62),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24)],[(0x2222222222222222222222222222222222222222222222222222222222222222,1),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56)],[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6),(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7),(0xffffffff000000000000000000000000ffffffff00000000,32)],[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)],[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)],[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xcccccccccccccccc0000000000000000cccccccccccccccc,62),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)],[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xcccccccccccccccc0000000000000000cccccccccccccccc,62),(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63)],[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_107==dom_107)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_107 gM v ys):RunD true dom_107 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_107 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 2 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 3 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 6 i = true) := by
  refine ⟨?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 2 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 3 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := zall.2.2
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_107 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 4=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD true dom_107 gM s xsM):False:=by
  have hmin:4≤s:=by have hl:=run_len h;change 5≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_107 roots_107 goal_107 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_107
theorem lowS_107:Lower true dom_107 roots_107 goal_107 7:=S_107.noCircuit
theorem lowS_114:Lower true dom_114 roots_114 goal_114 5:=lower_slice_b [(0x50005000500050000000000000000,2,66)] (by decide +kernel) lowS_50
def isoMvS_113:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)]
theorem lowS_113:Lower true dom_113 roots_113 goal_113 4:=lower_iso_b isoMvS_113 (by decide +kernel) lowS_43
def isoMvS_82:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_82:Lower true dom_82 roots_82 goal_82 4:=lower_iso_b isoMvS_82 (by decide +kernel) lowS_50
namespace S_115
def pG:List (Nat×Nat):=[(1,33),(2,18),(2,34),(2,66),(3,19),(3,35),(3,67),(16,18),(16,48),(16,80),(17,19),(17,49),(17,81),(32,33),(32,34),(32,48),(64,66),(64,80),(65,67),(65,81),(65,97),(96,97),(96,98),(96,112)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xffffff
def xsM:=roots_115.map (·&&&dom_115)
def gM:=goal_115&&&dom_115
def NN:Nat→Nat
|4=>3
|5=>2
|6=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0x8e5cc4bf691888c
|5,0=>0x5852e245e2
|6,0=>0x88c8c
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf000a000f000a000f000a000f000af000c000f000c000f000c000f000cf000e000f000e000f000e000f000ef000f000f000f000000000000000030002000300020003000200030002f000f00000000000f000f00000000a000a000a000a000a000a000a000af0000000f0000000f0000000f0000c000c000c000c000c000c000c000c0000000000000000f000c000f000c
|_,_=>0
def sP:Nat→Nat
|0=>0x6421364129643218642176421543210
|_=>0
def sO:Nat→Nat→Nat
|4,0=>0x294aa05
|5,0=>0x2aaf6
|6,0=>0x1a5
|_,_=>0
def wAt:=mkWire dB 10 116 0xfffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 4 9
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x234859148d
|_=>0
def oO:Nat→Nat→Nat
|4,0=>0x8000
|5,0=>0x18a1
|6,0=>0x40
|_,_=>0
def PO:=mkPO wAt oP oO 10 4 15 7
def pmP:Nat→Nat
|0=>0x1fbc0e0
|_=>0
def pmB:Nat→Nat→Nat
|4,0=>0x80
|5,0=>0x19
|6,0=>4
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 3 (j%128);fld (pmP (k/32)) 5 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_51 5 roots_51 ops++addP pm 1 dom_114 5 roots_114 ops++addP pm 2 dom_99 4 roots_99 ops++addP pm 3 dom_113 4 roots_113 ops++addP pm 4 dom_82 4 roots_82 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_115 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_51 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_114 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_99 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_113 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_82 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_51 5 s (0,roots_51.map (·&&&dom_51)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_115 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_51 h
def symsG:List (List (Nat×Nat)):=[[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_115==dom_115)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_115 gM v ys):RunD true dom_115 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_115 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 3 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 2 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 6 i = true) := by
  refine ⟨?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 3 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 2 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := zall.2.2
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_115 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 4=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD true dom_115 gM s xsM):False:=by
  have hmin:4≤s:=by have hl:=run_len h;change 5≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_115 roots_115 goal_115 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_115
theorem lowS_115:Lower true dom_115 roots_115 goal_115 7:=S_115.noCircuit
def isoMvS_121:List (Nat×Nat):=[(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_121:Lower true dom_121 roots_121 goal_121 7:=lower_iso_b isoMvS_121 (by decide +kernel) lowS_107
def isoMvS_122:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_122:Lower true dom_122 roots_122 goal_122 7:=lower_iso_b isoMvS_122 (by decide +kernel) lowS_115
def isoMvS_90:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_90:Lower true dom_90 roots_90 goal_90 5:=lower_iso_b isoMvS_90 (by decide +kernel) lowS_51
def isoMvS_89:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)]
theorem lowS_89:Lower true dom_89 roots_89 goal_89 4:=lower_iso_b isoMvS_89 (by decide +kernel) lowS_43
def isoMvS_120:List (Nat×Nat):=[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0,60),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_120:Lower true dom_120 roots_120 goal_120 4:=lower_iso_b isoMvS_120 (by decide +kernel) lowS_43
namespace S_123
def pG:List (Nat×Nat):=[(1,9),(1,33),(2,18),(2,34),(2,66),(3,11),(3,19),(3,35),(3,67),(8,9),(8,72),(10,11),(10,26),(10,42),(10,74),(16,18),(16,48),(16,80),(17,19),(17,25),(17,49),(17,81),(24,25),(24,26),(24,56),(24,88),(32,33),(32,34),(32,48),(40,41),(40,42),(40,56),(40,104),(64,66),(64,72),(64,80),(65,67),(65,73),(65,81),(65,97),(96,97),(96,98),(96,104),(96,112)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfffffffffff
def xsM:=roots_123.map (·&&&dom_123)
def gM:=goal_123&&&dom_123
def NN:Nat→Nat
|4=>6
|5=>0x2a
|6=>0x8a
|7=>0x37
|8=>8
|9=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0x27cd524cd21e2261a9be11c4c05a8f
|5,0=>0xe6231d3aacb6338b39e0aedcda580e9aea8956d469de868ca4685c25e68f56ec95617e5139d505e34fb9a4f59a480f6413d03db0e3b333360253027c1c9d81bc0f1a9b91a50516bb01420e1357212e1910f391076e0e0ff0914808cd306ced065960634a031ac00be4
|6,0=>0xa326d9e9f29c37196744956d493883893d588ed5864d685d9f843318273080ec17423b729856fbf76e6e16e2fa6cab36bf9f6a63266ca465747634aa62fdb5b2fc5a6e059b765964f5815157aaf55fe153f5150ae54f3fe4ea6b4c97a4abed48dfe48b0e47d5847918476a046af041f613e1673db0e3cf753ccfa3cbdc3b41136730362bb356cc3562d34bff33da932e3831b5930efc305982f9f22f2f02ea172e7992ca302c7372b5792877127665269652387420d99208a1208691feb71f4a61e9741e69d1e0c41d3461bde31b81f1ac331a2a719c0d171bb16bb015ed615059146a813fe612e29128ff12684126451241e120a411b21116381127a108811014d0fa590e9620e1800e0130dede0da4b0d4f40b3e10b32b0b3240aa5e0a352094e40759106fb105b3205a9904a5b03f5503dab02fbb028780192b015f700a7a
|6,1=>0xf09d2d5213cf60fc8b39c7114bb776ba0ecb1cb4b179daa6f8
|7,0=>0xfc777f3913dc126cd29fc7803bd1e19c5e7877a77b99d7284b666136240e5f86f574df544c552e794b3f447260463ab4529442f96413823f9493df5c3c2b63b21c391043004b2f8832dc552cd922a9472a03929aae259bd23a93205631f1651e7811e5361d0481861b15edf143940fff30fa2d0dbd30d8d10cc9509d39048d003cf302c29020580158b
|8,0=>0xcdd92a269a6900d62b5b47c6832d0c1cf4b07721
|9,0=>0x62b5b
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c50f050e050f050e050f050e050f050ef000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0c0c0f0f0c0c0f0f0c0c00000000f0f0f0f0f0f00000f0f0f0f0f0f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f000f0f0f000c0c0c000c0c0c00f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f0f000f0f0f000f0f0f000f0f0f00f0c0a080f0c0a080f0c0a080f0c0a08e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
|0,1=>0x5050505050505040505050505050504f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e5050505050505050505050505040504f0f0f0f0f0f00000c0c0c0c0c0c00000000f0f00000f0f00000f0f00000e0ef000f000f050f040f000f000f050f04f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00f000f000f000f00000000000f000a00000000f0f0f0f000000000f0f0000000030000000300000003000f000f00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0c0c0c0c0f0f00000c0c0000f0f0f0f0f000f000f0f0f0f0f000f00f0c0f0c0f0c0f0c0f0c0f0c00000000
|0,2=>0x5010501050105000501050105010500e0e0e0e0e0e0e0e0e0e0e0e00000000f0f0f0f000000000f0f0e0e0000000000000000f0f0f0f000000000f0f0e0ef000f000f000f000a000a000a000a003030202030302020303020203030202a0f0a0e0a0f0a0e0a0f0a0e0a0f0a0ef0f0f0c0f0f0f0c0f0f0f0c0f000f00e0e0e000e0e0e000e0e0e000e0e0e00f0f0f0f0f0f0f0f0f0f0f0f0f0f00005010501050105010501050105000500f0f00000f0f00000f0f00000f0c0000f000f000f0f0f0c00000000000000000000f0f00000f0f00000f0f00000c0c5050404050504040505040405050404f0c0f0c0f0c0f0c0f0c00000f0c0000
|0,3=>0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f00000f0f00000f0f0e0e0f0f0e0e0000000000000000f0f0f0e0f0f0f0e3030303030303030303030300000000f0f00000f0f00000f0f00000c0c00000000000000000000f0f0c0c0f0f0c0cf0f0f0c0f0f0f0c0000000000000000f000f000f000f000f050f040f050f04a0a0a0a0a000a000a0a0a0a0a000a00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0cf0f0f000f0f0f000f0f0f00000000000000000000000000f0f0f0c0f0f0f0cf000f000f000f000f050f050f040f040000000000000000f000f000f0f0f0c505050005050500050505000505050000e000e000e000e000e000e000e000e
|0,4=>0xf0f0f0f000000000f0f0f0f0f0f0c0c1010101010101010101010100000000000000000000000000000000f0f0a0a0000f0f00000f0f00000e0e00000e0e5050505050005000505050505000500a0a0f0f0a0a0f0f0a0a0e0e0a0a0e0e00f000f000c000c000f000f000c000c3030303030300000303030303030000f000f0e0f000f0e0f000f0e0f000f0ef0f0e0e000000000f0f0e0e00000000f0f0f0f0f0f0f0c0f0f0f0f0f0f0f0cf0f000f0f0f000f0f0f000c0f0f000cc0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000303030300000000030300000000000000f000f00000000000c000cf0f05040f0f05040f0f05040f0f0504
|0,5=>0xf0f0f0f000000000f0c0f0c00f000f000f000f000f000c000f000c0000000000000000f0f0e0e0f0f0e0ef0f00000f0f00000f0f0f0c0f0f0f0cf0f05050f0f05050f0f04040f0f0404f050f040f050f040f050f040f050f040000505000005050000040400000404000000000000e0e0000000000000e0e0000000000000000505040405050404f0f0f0f0f0f0f0f000000000f0f0a0af0f0f0f0f0f0f0f0f000f000f000f000000f0c00000f0c00000f0c00000f0c303030303030303030303030303000010101000101010001010100010101000000e0e00000e0e00000e0e00000e0ef0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c
|0,6=>0xf000f000c000ce0e0e0e0e0e00000e0e0e0e0e0e0000f0f0f0f0f0f0f0f000f000f000c000c0000000000000000e0e0e0e0e0e0e0e00f000f000f000f000f000a000f000a10101010101000001010101010100000000000000000000f0f0f0f0c0c0c0cf0f0f0f000f000c0f0f0f0f000f000cf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a5050505040404040505050504040404f0f0f0f0f0f0f0f00000f0c00000f0cb0b0b0b0b0b0a0a0b0b0b0b0b0b0a0af0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0000000000000000f0c0f0c0f0c0f0cf0f0f0f030303000f0f0f0f03030300f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e
|0,7=>0xf0f0f0f050504040f0f0f0f05050404f0f00000f0f0f0f0f0f00000f0f0c0c30303030303030303030300030303000000000000000000f0f0f0f0f0f0c0c000000000000000000000000f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f0f000f0000f000f000f000f000f000f0000000000000000f0f0e0e000000000f0f0e0e00000000f0f0f0f000000000c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0aa000b000a000b000a000b000a000b00a0a0a0a0a0a0a0a0f0f0f0f0f0f0a0af0f0f0f0f0f0f0f0f0f0f0c0f0f0f0c0000f0f00000f0f00000f0f00000000f0f0f0f0f0f0f0f000000000f0f0f000000000000000000f0f0f0f0f0f0f00
|0,8=>0xf000f000f000f000a000a000a000ad0d0d0d0d0d0d0d0d0d0d0d0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f0c0ca0a0a0a0a0a0a0a0f0f0e0e0f0f0e0e00f000e000f000e000f000e000f000e0000f0e00000f0e00000f0e00000f0ef0f0f0f00000f0f0f0f0f0f00000c0c303030303030303030303030300030000000000f0f0c0c000000000f0f0c0cf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0ce0e0e0e0e0e0e0e0e0e00000e0e0000505050505050505050504040505040400f000f000f000f000f000f000a000a00f000f000f000f000f000f000c000c0000000000000000f0f0f000f0f0f00a0a0a0a0f0f0f0f0a0a0a0a0e0e0e0e
|0,9=>0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a303030303030303030300000303000000003030000030300000303000000000000000000000000303020203030202c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c00f000f000f000f000e000e000e000e0000000050504040000000005050404505050505050505050505050500050050505050505050005050505050505000050004000500040005000400050004f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0ef0f0f0f0f0f0c0c0f0f0f0f0f0f0c0ca0a0a0a0f0f0e0e0a0a0a0a0f0f0e0ef0f0f0f000f000f0f0f0f0f000f0000f000f0f0f000f0f0f000f0f0f000f005040504050405040504050405040504
|0,10=>0xf000f000f000f000c000c000c000cf0f0f0f0f0f0f0f0f0f0f000f0f0f000000000000000000505050504040404f030f030f030f000f030f030f030f00f0f0f0f0f0f0f0f0f0f0e0e0f0f0e0ef030f030f030f030f030f030f000f00f000f000f0f0f0c0f000f000f0f0f0cf0f0f0f0f0f0f0f0f0f0f0f0f0c0f0cf0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e00000000f0f0a0a000000000f0f0a0a5050505050505050505050500000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c3030300030303000303030003030300f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
|0,11=>0xf000f000f000f000f0000000f0000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0000000000000000f0f0f0f0f0f000000000000f0f0f00000000000f0f0f00f0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00f000c000f000c000f000c000f000c50505050505050504040404040404040000f0f00000f0f00000c0c00000c0c
|_,_=>0
def sP:Nat→Nat
|0=>0xb13080e0c040324080f0e030c230c080e030422040c0919082103080c0b0f20040e0c030f1f040c08191e090f0e0c04031d0c081403041c0c0e0803041b0c080e130f120403080f0e1a040c001918090e0f08030417080c1403160b080f0e0304150c081413120f08110b1003040f0e0d080c0b0a0903080706050403020100
|1=>0x80f0e38040f03370e360e080f11043503080e0c0f340304070018020f0408030e33030807040f06080f0e030c3203040f310e3004030f0e0c2f080c0f0b030a0f0c0819042e0c0e08040f2d0c081409130b0c0e08040f2c030f042b0e2a04030c0f0e29080f0e030428040308070f27080c140426190f03040e0c250f080711
|2=>0x80c04030b3c0c080f04130e4804030c0f0e143704030e080f0c47040c0f080e460c08030e043b04080e0c030f450e0802031104050308040e0c0f440c08030f040943080c040f030e420f08030c040e4103040e0c080f400e080f0c04033f030c0e08040f3e030f0c080e3d0c0803043c3b03080f0e3a2b080f03110e390304
|3=>0x30a030c04080f0e570e0c0f08030456040e0f02033703080e04550f540c08030f040e53080c040f260e190c080e1409041303040f0c0e0852040c0803190f5103080f0c0e363904080e03500f02080c0f0e04034f0f0c0e0803044e0e0c0f0803044d030c0e08040f4c0e030c040f054b030c040e0f084a0f080e04130c490f
|4=>0x30f0e08640c08030e04633b03080e04620f0204080f0c0e0361040c0f08180e460f0c0e086003130f080e0c04035f0c080f09040e3c03080f0e040c5e030c0f080e045d03080e0c040f5c0c08030e04220c08140309040b030c040e080f5b04030f0e080c5a0e080f0c040335030c0f08040e59040c0e08030f580c080f0e04
|5=>0x72030c0f04670e2a0e080f0c0304710c080f09130e0b0c08030e04632203080f0c0e36340e080c110f05130e080f0c0304700f08040c030e6f0f0c0800190413040c0e08030f6e0f08030e0c046d030c0e046c0f18030e0f08046b040c0e08030f6a0c080e04690f0904080f0e0c03680f0c0467030e6603080e0c0f0465040c
|6=>0x80f0e04037b0c08030e041922040c0803190f1e0f080e04037a79040c0f0e140846040c0800190f0903080c14050b03040f0e0c29040c0003190f18030e0f0804186b040c0e08000f7804080f03110e360e0c0f18670313080c0f140403770f0c0e0003047604030f0e08750e0c030f04087403080e0c040f730e0c08030426
|7=>0xe870f080e1104137903080e04860f0203040e0c0f0801030c0e08040f8503080e04550f3603040c07000f18030c0f0e0408840f0e030804830f08040e030c820e080f0c8103130f0c040e030880040c0f0e08037f080c040e030f7e03080f0c040e7d0f0c081904133c0c080f0e03047c040c0f0319082103080f0c0e04340c
|8=>0x30f090c9704030c080f0e9603080f0c0e3403040f0c080e950c080f0e940413040c0f0e0308930e08040f0c03920e0803040f0c9104080c07030f4803040e0c900f180304080f0e148f0f0c0403080e8e0c080f0e03048d030c0f0e04088c04030f080e0c8b03040e0c080f8a080c040e0f03890f08040c030e8804080c110f
|9=>0xf090413030f0c040e0b086003080c040f0e9e0304080f0c020e360e0c040867030f0904030c0f0e08210c080f0e04039d03080f0e140c340c08030e040f12030c0f08040e9c0c0804030f0e9b0c080403130e22030f0e0804609a040c03080f0e990f0e03080476830c080403130e3b0f0e0304130c980c080e14030426040e
|10=>0xf0c0e08046c0c08030e19040f05040c080f0e0387040c080e1403090f0c080403130e6303080c0f050e0b0f0c08030e0469040f08030e0c49030f080e0c04860f0c0804030e3c03040e0f0c0208a1040f080e0c030750030f080e07045503040e0f0c08a10e080f0c0204031304030c08a00f0e140f0c03089f040e0b0e0c08
|11=>0x866030c0f0818040e0b03080c040f050ea40c080f0e1404031303040e0c020818030e0c0f18046703080f0c02040e0b030f0e04088f040f0c080003190304080f0c0ea30304080f0e140c360f080e03040c790f0c0e0867031303040e0f0c0831040f0c0e080300a20e080c040f0305260f080e040c037a030f0c0e08046003
|12=>0xe03089f040e0c08030f090f0c0e080403130304080f0c0e3604030c0f180e00040c080f0e031494040f0c030e1908a203040e0c070f08180f0c080403130e3c040c080f0e0394030c0408670f0e140f0c08030e0463040c03089f0f0e14030e080f0c04810f0c0e04031308a50f0c0e0403130876030f0e04082b040f0c030e
|13=>0x4030f0c0e0804030f0e0c08a004030c080f0e1403040e080f0c0204030f0c0e08030f0c0e040867040f0c
|_=>0
def sO:Nat→Nat→Nat
|4,0=>0xca814501ea029402a8005
|5,0=>0x8a310e6210c40987e30f661e0c3a987230de61b0c34986630c66180c2e985a30ae6150c28984e30966120c229842307e60f0c1c9836306660c0c16982a304e6090c10981e30366060c0a9812301e6
|6,0=>0x59ceb1dd603ab97564eaadd52b29e752eea41d44ba8274f6e9d1d36ba6674bee961d28ba4a7486e8f1d1aba2f6450e885d0d3a137418e815cff39f773e0e7a98f1b9dc73aae739ce3b9c07372e6c9cd5b9a4733ae659cc7b9887302e5e9cb9b96c72cae57d8acb1527296e511c9eb936725ee4a1c90b91a7
|6,1=>0x912f209e3dbc7478dcd19de303c5978a4f12de223c3d786cf0bde143c217834f04de063c0577fcefdddf83be977c4ef6ddea3bcd778ecf01ddcbbb27756ee91dcebb96771eee21dc0bb7a76e6edb1db2bb5e76aeed459a5b344767aecd9d97bb287642ec69d8a330d760cebfdd7c3af175d4eb8dd6e3ad57
|6,2=>0x267bcc87982f2e9e59bcac794af279e4bbc907
|7,0=>0x199df303e588ca1192232046397c6318a9f11461b7c27182e302b5fe7bed17ba2f345df7bb0f7422e535c37b78f6d22d6bda67b3ef65e2c7c5887b02f5e9eb9456b7ac8f5722aabd4e7a8ef501e9cbd318a531489e8dbd138a17140e27e3cf489daf39626ec4d67
|8,0=>0xd3cfa5df483e8a6d06f9f1f3abe6e7
|9,0=>0x6a56
|_,_=>0
def wAt:=mkWire dB 185 124 0xfffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 8 15
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 9 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x30f444200f0e40c310c514003f0e0840c78180e43c21630f01065030e5403d030743831040f40c310f0c49838040940c3d110b81039030c6b80d040243c31043600839030c43c31020e44420030c43c310f0c43c210e0843831131400c11040e43c39030e40c15040f4383d040341039030c4383105070103d040e43831030f43c01030e438210b0901039030f4383d
|1=>0x30f438211908c0c3904084303d040783831031e060390f084100d040043821130ec100d030f43d8904078383113020100d0f0c44c50040343c39671483c39040841299031883c21110800c310f0c40c3903054103d0002838210f0c43c02030e438210f0c40c1d0e0c44c030304438211108c103d030c422c10b0fc1039190cc100d030e58c3b030b41039090ec100d
|2=>0x4034100a0f0c44c3b040340c39630fc1065030e43c01030e438217a0cc0d55040c40c78140843c39040e4103d0e0f6cc33041843c21031e8003d0e0840839030c43c310403410210f0840c2e040e43c399f0440c210e08430871408c3c3908b641026030f4983f040940c3d04b540c0a0f0c58c3f041940c390436808390f0c40c11040f40c31040340c390e0842400
|3=>0x3085d833049f40c21630f04c3904035e823130c40c11040940c3d0e0f6d023090c40c3da10e408210f0c4100d031443c39088740c520f0e431c9130fc0c11090ec0c3d0e0c43c210708c3831670cc3c39040847833180e43c21b70fc1c210e0c40ec10b0fc1039031483c39030c44c33030440c310f0c4101d0e0c41400040f438210f07410310e0c43c210e0843831
|4=>0xf0e40c3d0e0f44c39040341039040f41066030e46433030e4101d0e0c44c3b0403408210f0c40c1d0e0c410310e0c408210f0c4100d0f0c43c390c084103903084100d030f42c21040e4143b040f408390f0c40c3d0408450230f0e44c53040343c390436850310f0e41464040f40c390b18810390f08439c9130fc100d630fc4c390403580330400438219f1483c39
|5=>0xf0e46421030e43c210e0c44c3b040340c510f0e43c39040841065030e43c3903084100a0f0c44c23040344c21040359c30040846423030e410390f0841439040f4100d0f0e43c210f0c410210f08410390f0c59c33040840c390e084083b0f0c450310f0e44c3303044100d0408408230f0c40c010e0840c15040f40d55040c410010e08410020e084103d030e40c52
|6=>0xc0843c390f0c41021030840c3d0403408390f0c420390f0840c51
|_=>0
def oO:Nat→Nat→Nat
|5,0=>0x48024012008104001c40e007003081800c006003001800a205002801400a005002801400a004102000c406003001800c0042020008804000200000000000000000000000
|6,0=>0x42021010267e33f01f80fc07e03f01f80f667b03d81ec0f067803a99c8ce406f33781bc0d866c03601b00d806933481a40cc6633301974cba05d02d19680ae65432a0144ca204e32701380966483229908c7e63c31c98d8c6663031698b405462a013989c0486240
|6,1=>0x7b1bccde06f007803b4dd46e73738390dc26de36d9b6c1b60db06c1b54da46d20679b30d926c90631b0cd806c0060030017a6bd05e82f417a0ba35d02e81740ba05b9ad0d626ae35702acd560ab0541a94d4469f34e1a64d2c6933498240d2008d3468228d0e6843
|6,2=>0x2287113871c2ce107053811bfcdf86f93
|7,0=>0x60cb0257f2be95ecaf25772ba95ccae256f2b695acad25672b2958cac255f2ae956cab25572aa954caa254f2a6952ca925472a2950ca8253f29e94eca7253729a94cca6252f29694aca52527292948ca4251f28e946ca325172
|8,0=>0xc58e287123890c40e1c70c3851
|9,0=>0x18c0
|_,_=>0
def PO:=mkPO wAt oP oO 18 8 255 13
def pmP:Nat→Nat
|0=>0x10c000a6000830003f0002c0002a000250002300022000200001f0001d0001c000170001500014000130001200011000100000f0000e0000c0000a0000800007000050000400003000020000100000
|1=>0x4802f4203f400a34003f4002f40025400124000940002400002803c210a2210921603f160141600c0a12c0583f0580604816046110403f0203f0143f014110103f00a0300a010082f00615004010023f
|2=>0xca13fca02cc203fc013fc00bfc007fc0041c002bc0023c0008c0001a103a9100a8103f8083f8003f800048000280001800006043f604216003f5047f50079
|_=>0
def pmB:Nat→Nat→Nat
|5,0=>0xd80360000380000000018000000000000003004e0000000020010020000000000000
|6,0=>0x230100013c09600d838408000000e1c1000ee020018043800000100000000c0000000040a9040044000083014708e4981009000200100cf0000b8e00000000002300000020008dc0040000200000000500009366cec0001800202012000100000b6028408a12683459c001006c01b00
|6,1=>0x20420586010f1440d
|7,0=>0xc9aad686c7ae74a0f3e30f64cb32ac9577e51e4d52c1e51accd2d389081aa589d1269704e2f9902c0b3e751c340c682a
|8,0=>0xaaaab15795253c
|9,0=>0x1c
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 7 (j%128);fld (pmP (k/32)) 20 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_59 7 roots_59 ops++addP pm 1 dom_91 7 roots_91 ops++addP pm 2 dom_107 7 roots_107 ops++addP pm 3 dom_115 7 roots_115 ops++addP pm 4 dom_121 7 roots_121 ops++addP pm 5 dom_122 7 roots_122 ops++addP pm 6 dom_51 5 roots_51 ops++addP pm 7 dom_90 5 roots_90 ops++addP pm 8 dom_114 5 roots_114 ops++addP pm 9 dom_43 4 roots_43 ops++addP pm 10 dom_57 4 roots_57 ops++addP pm 11 dom_75 4 roots_75 ops++addP pm 12 dom_89 4 roots_89 ops++addP pm 13 dom_99 4 roots_99 ops++addP pm 14 dom_105 4 roots_105 ops++addP pm 15 dom_106 4 roots_106 ops++addP pm 16 dom_113 4 roots_113 ops++addP pm 17 dom_120 4 roots_120 ops++addP pm 18 dom_50 4 roots_50 ops++addP pm 19 dom_82 4 roots_82 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_123 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_59 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_91 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_107 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_115 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_121 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_122 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h6;exact cpcs (by decide +kernel) lowS_51 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h7;exact cpcs (by decide +kernel) lowS_90 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h8;exact cpcs (by decide +kernel) lowS_114 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h9;exact cpcs (by decide +kernel) lowS_43 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h10;exact cpcs (by decide +kernel) lowS_57 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h11;exact cpcs (by decide +kernel) lowS_75 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h12;exact cpcs (by decide +kernel) lowS_89 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h13;exact cpcs (by decide +kernel) lowS_99 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h14;exact cpcs (by decide +kernel) lowS_105 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h15;exact cpcs (by decide +kernel) lowS_106 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h16;exact cpcs (by decide +kernel) lowS_113 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h17;exact cpcs (by decide +kernel) lowS_120 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h18;exact cpcs (by decide +kernel) lowS_50 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h19;exact cpcs (by decide +kernel) lowS_82 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_59 7 s (0,roots_59.map (·&&&dom_59)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_123 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_59 h
def symsG:List (List (Nat×Nat)):=[[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7),(0xffffffff000000000000000000000000ffffffff00000000,32)],[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14),(0xffffffff000000000000000000000000ffffffff00000000,32)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_123==dom_123)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_123 gM v ys):RunD true dom_123 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_123 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 6 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 42 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 6 i = true) ∧ (∀ i, 48 ≤ i → i < 96 → Z 6 i = true) ∧ (∀ i, 96 ≤ i → i < 138 → Z 6 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 7 i = true) ∧ (∀ i, 48 ≤ i → i < 55 → Z 7 i = true) ∧ (∀ i, 0 ≤ i → i < 8 → Z 8 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 9 i = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 6 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 42 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 48 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 42 96 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 7 48 = true)
  · exact span_ok (by decide +kernel : span (Z 8) 8 0 = true)
  · exact span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := zall.2.2.1
private theorem z6_1 : ∀ i, 48 ≤ i → i < 96 → Z 6 i = true := zall.2.2.2.1
private theorem z6_2 : ∀ i, 96 ≤ i → i < 138 → Z 6 i = true := zall.2.2.2.2.1
private theorem z7_0 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := zall.2.2.2.2.2.1
private theorem z7_1 : ∀ i, 48 ≤ i → i < 55 → Z 7 i = true := zall.2.2.2.2.2.2.1
private theorem z8_0 : ∀ i, 0 ≤ i → i < 8 → Z 8 i = true := zall.2.2.2.2.2.2.2.1
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := zall.2.2.2.2.2.2.2.2
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_123 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact (if h : i < 48 then z6_0 i (Nat.zero_le i) h else (if h : i < 96 then z6_1 i (by omega) h else z6_2 i (by omega) hi))
  · exact (if h : i < 48 then z7_0 i (Nat.zero_le i) h else z7_1 i (by omega) hi)
  · exact z8_0 i (Nat.zero_le i) hi
  · exact z9_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD true dom_123 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_123 roots_123 goal_123 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_123
theorem lowS_123:Lower true dom_123 roots_123 goal_123 10:=S_123.noCircuit
def isoMvS_146:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_146:Lower true dom_146 roots_146 goal_146 4:=lower_iso_b isoMvS_146 (by decide +kernel) lowS_50
def isoMvS_162:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48)]
theorem lowS_162:Lower true dom_162 roots_162 goal_162 4:=lower_iso_b isoMvS_162 (by decide +kernel) lowS_50
def isoMvS_176:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_176:Lower true dom_176 roots_176 goal_176 4:=lower_iso_b isoMvS_176 (by decide +kernel) lowS_50
namespace S_178
def pG:List (Nat×Nat):=[(2,18),(2,34),(2,130),(16,18),(16,48),(16,144),(32,34),(32,48),(32,160),(128,130),(128,144),(128,160)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xfff
def xsM:=roots_178.map (·&&&dom_178)
def gM:=goal_178&&&dom_178
def NN:Nat→Nat
|3=>3
|4=>4
|5=>2
|6=>1
|_=>0
def HT:Nat→Nat→Nat
|3,0=>0x65e20500ee352c7
|4,0=>0x1bb4608a16086370147b
|5,0=>0x4fcf42bd73
|6,0=>0x4fcf4
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xa0008000a00080000000000000000000a0008000a000940014001400140000000000000000001400140010001280028002000200000000000000000002800280020002500050005000500000000000000000005000400050004a000a000a000a000000000000000000080008000800080001400000014000000000000000000000010000000100000000280028000000000000000000000000002800050000000500000000000000000000000500000005000000000000a000a000000000000000000000000000a000940014001400140000000000000000001400000014000280028002800280000000000000000002800280000000500050005000000000000000000000005000500050000a000a000000000000000000000000000a000a0000000100010001000100000000000000000001000100010001280028002800280000000000000000000000000000000500000005000000000000000000000005000000040000
|_,_=>0
def sP:Nat→Nat
|0=>0x13821382123843821c82b353128a21839821726543210
|_=>0
def sO:Nat→Nat→Nat
|3,0=>0x8411004
|4,0=>0x6d565454c5
|5,0=>0x95205
|6,0=>0x294
|_,_=>0
def wAt:=mkWire dB 16 179 0x7ffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 4 10
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 4 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x384c5214e131605
|_=>0
def oO:Nat→Nat→Nat
|3,0=>0xc0180
|4,0=>0xa0c9830
|5,0=>0x3051
|6,0=>0x60
|_,_=>0
def PO:=mkPO wAt oP oO 10 4 15 7
def pmP:Nat→Nat
|0=>0xfa730
|_=>0
def pmB:Nat→Nat→Nat
|3,0=>8
|4,0=>0xc0
|5,0=>0x14
|6,0=>4
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 3 (j%128);fld (pmP (k/32)) 4 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_50 4 roots_50 ops++addP pm 1 dom_146 4 roots_146 ops++addP pm 2 dom_162 4 roots_162 ops++addP pm 3 dom_176 4 roots_176 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_178 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_50 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_146 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_162 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_176 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_50 4 s (0,roots_50.map (·&&&dom_50)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_178 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_50 h
def symsG:List (List (Nat×Nat)):=[[(0xffffffff00000000ffffffff00000000,96)],[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16)],[(0xffffffff00000000ffffffff00000000,96),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16)],[(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff0000ffff0000ffff0000,112)],[(0xffff0000ffff0000ffff0000ffff0000,112)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14),(0xffffffff00000000ffffffff00000000,96)],[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffffffff00000000ffffffff00000000,96),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff0000ffff0000ffff0000,112),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff0000ffff0000ffff0000ffff0000,112),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_178==dom_178)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_178 gM v ys):RunD true dom_178 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_178 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 3 → Z 3 i = true) ∧ (∀ i, 0 ≤ i → i < 4 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 2 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 6 i = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 3) 3 0 = true)
  · exact span_ok (by decide +kernel : span (Z 4) 4 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 2 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := zall.1
private theorem z4_0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := zall.2.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := zall.2.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := zall.2.2.2
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_178 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3_0 i (Nat.zero_le i) hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 4 3=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD true dom_178 gM s xsM):False:=by
  have hmin:3≤s:=by have hl:=run_len h;change 4≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_178 roots_178 goal_178 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_178
theorem lowS_178:Lower true dom_178 roots_178 goal_178 7:=S_178.noCircuit
theorem lowS_179:Lower true dom_179 roots_179 goal_179 8:=lower_slice_b [(0xa000a000a000a0000000000000000000a000a000a000a,32,33)] (by decide +kernel) lowS_178
def isoMvS_155:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_155:Lower true dom_155 roots_155 goal_155 7:=lower_iso_b isoMvS_155 (by decide +kernel) lowS_59
def isoMvS_171:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xcccccccccccccccc0000000000000000cccccccccccccccc,62),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)]
theorem lowS_171:Lower true dom_171 roots_171 goal_171 7:=lower_iso_b isoMvS_171 (by decide +kernel) lowS_115
def isoMvS_185:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)]
theorem lowS_185:Lower true dom_185 roots_185 goal_185 7:=lower_iso_b isoMvS_185 (by decide +kernel) lowS_115
def isoMvS_147:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_147:Lower true dom_147 roots_147 goal_147 5:=lower_iso_b isoMvS_147 (by decide +kernel) lowS_51
theorem lowS_54:Lower true dom_54 roots_54 goal_54 5:=lower_slice_b [(0x50005000500050,16,20)] (by decide +kernel) lowS_50
def isoMvS_163:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]
theorem lowS_163:Lower true dom_163 roots_163 goal_163 5:=lower_iso_b isoMvS_163 (by decide +kernel) lowS_54
def isoMvS_169:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)]
theorem lowS_169:Lower true dom_169 roots_169 goal_169 5:=lower_iso_b isoMvS_169 (by decide +kernel) lowS_51
def isoMvS_177:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]
theorem lowS_177:Lower true dom_177 roots_177 goal_177 5:=lower_iso_b isoMvS_177 (by decide +kernel) lowS_54
def isoMvS_139:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_139:Lower true dom_139 roots_139 goal_139 4:=lower_iso_b isoMvS_139 (by decide +kernel) lowS_43
def isoMvS_153:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_153:Lower true dom_153 roots_153 goal_153 4:=lower_iso_b isoMvS_153 (by decide +kernel) lowS_43
def isoMvS_161:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]
theorem lowS_161:Lower true dom_161 roots_161 goal_161 4:=lower_iso_b isoMvS_161 (by decide +kernel) lowS_50
namespace S_187
def pG:List (Nat×Nat):=[(1,9),(1,33),(1,129),(2,18),(2,34),(2,130),(3,11),(3,19),(3,35),(3,131),(8,9),(10,11),(10,26),(10,42),(10,138),(16,18),(16,48),(16,144),(17,19),(17,25),(17,49),(17,145),(24,25),(24,26),(24,56),(24,152),(32,33),(32,34),(32,48),(32,160),(40,41),(40,42),(40,56),(40,168),(128,129),(128,130),(128,144),(128,160),(136,137),(136,138),(136,152),(136,168)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3ffffffffff
def xsM:=roots_187.map (·&&&dom_187)
def gM:=goal_187&&&dom_187
def NN:Nat→Nat
|4=>3
|5=>0x20
|6=>0x3d
|7=>0x16
|8=>4
|9=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0x66205620d10b4d4
|5,0=>0xf0749da9bbd6a73cb0989e90590e7f822e37dcd776f5b723ef6eccd6d0dc69ad46672662c9b61eb6609d1608b3518063b7a03911737ece370ea2d18927de21a2dc1907b175961705c166de0e6800c9c4
|6,0=>0xfbf20e6ba5d6a73c7441b9b10b8f93b048ba22a79a7a495ec6948cc89ec18320d817197ed6c783fd76ab16e7236d0b86ca9d6c24b66327600bc5eec45d9f05d0365b47753c2753406525c151d274688b3e6eb3cfe235f803220030f2f3025b2dcfc2cc652be232b70a279cf224e31f1651a3431499813dbb13b82125b4112fe0ffc10ee890e67a0d6fc0d15f097e503ab403770015cc00391
|7,0=>0xffb7f9fe3a9c0f57ca205cddb57886566504813340ce340c413f9b7308ca2f81024c411d1021a864145ba12f8f0d7b6074bb050d402aa9
|8,0=>0xe5ea9885d1770fe39bdf
|9,0=>0x3dbb0
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f00000f0f000000000000000000000f0f00000f0c0000f0f0f0f0f0f0f0f00000000000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f00000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f000f0050505050505050500000000000000000505050505050500f0f0c0c0f0f0c0c00000000000000000f0f0c0c0f0f0c0cf0f0f0f0c0c0c0c00000000000000000f0f00000c0c0000f0f00000f0f000000000000000000000f0f00000f0f0000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f00000000000000000f0f0f0f00000000f0f0f0f0f0f0a0a00000000000000000e0e0e0e0e0e0a0af000f000f000f0000000000000000000f000f000f000f00a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a0a0af0f0f0f0c0c0c0c00000000000000000f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f00000000000000000f0f00000f0f0000f0f0f0f0f0f000000000000000000000c0c0c0c0c0c0000
|0,1=>0xf0f0f0f0e0e0e0e00000000000000000f0f0a0a0e0e0a0a00000000f0f0f0f0000000000000000000000000c0c0c0cf030f030f030f0300000000000000000f030f030f000f0050105010501050100000000000000000501050105000500f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c0000f0f00000f0f000000000000000000000f0f00000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c0000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0000f0f0f0f0f0f0f0f0000000000000000000f000f000c000cf0f0f0f0f0f0f0f00000000000000000c0c0c0c0c0c0c0c0000f0f00000c0c000000000000000000000f0f00000c0c00000000000000000000000000000000f0f0f0f0f0c0f0cf0f0f0f0f0f0f0f00000000000000000f000f000f000f0000000000000000000000000000000000f0f0f0f0f0f0c0c00000000000000000000000000000000f0f0f0f0f0f0f00f0f0f0f0f0f000000000000000000000f0f0f0f0f0f0000
|0,2=>0xf0f00000c0cf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0c0f0c30303030303030300000000000000000303000003030000f0f0f0f0303030300000000000000000f0f0f0f03030000303030303030303000000000000000003030303030003000000000000000000000000000000000000f000f000c000c0000f0f00000f0f000000000000000000000f0f00000c0c30303030303030300000000000000000303030303030000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c0c00f0f0f0f0f0f0c0c00000000000000000f0f0f0f0f0f0c0c50505050505050500000000000000000505050505040504f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0cf0f0f0f0f000f0000000000000000000f0f0f0f0f000f000000f0f00000f0f000000000000000000000f0f00000f0cf0f0f0f0f0f0f0000000000000000000f0c0f0c0f0c0f00f000f030f000f0300000000000000000f000f030f000f00
|0,3=>0xf0f0f0f0f000f0000003030000030300000000000000000000030300000000f0f0f0f0f0f0f0000000000000000000f0f0f0f0f0f0f00f0f0f0f0f0c0f0c00000000000000000f0f0f0f0f0c0f0cf0f03030f0f030300000000000000000f0f03030f0f0000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0cf0f0f0f0f0f0f0c00000000000000000f0f0f0f0f0f0f0cf0f00000f0f0f0f00000000000000000f0f00000f0f0c0cf0f0f0f0f0f0f0f00000000000000000f0f0f000f0f0f0000000000f0f0f0f0000000000000000000000000f0f0f00505050505050505000000000000000005050505050005000000f0f00000f0f000000000000000000000f0c00000f0cf0f00000f0f000000000000000000000f0f00000c0c0000f000f0f0f000f0f00000000000000000f000f0f0f000f0000000000000000000000000000000000f0f0f0f0f0f000030303030303030300000000000000000303030300000000
|0,4=>0xf0f0f0f0f0f0f0f00000000000000000f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f00
|_,_=>0
def sP:Nat→Nat
|0=>0x634b08120c6881c1d083101c70d40107081a1cf84062808d3c1018a04043040608b01202070d0e74e040620d820c1018e1a68c840658108302018d0e4cb8406583082a2018d0e4ca03101c693241c18d10446070604806180c70d181c7871c34608161018a12182080e182840608080
|1=>0x201018e101c6ac100c6a31c1d58310407130e084031a1c713542018e1a1839d1c1018a04402031c1c6a4520c70d1031404062868e12101881c354031c34607440c7081a8d38406353012c207071a8d284062808d48101960420d0406203890c0c51602351831c3440c320c7071a8d104
|2=>0xe21a0406383961acc4031c346075c1c18e1a20d320e0c4011a18608080c7161ac018e10351875a101880e34712080c38a1c34c04061c50d1cc42030e2880e0c1018820383b0080c6871c2178310286821c4c4031a1c7135c101871a98701080c708023540406203ad1a182031438b0d
|3=>0x48304031c34607561018d20383ad080c4010e34f04063838d10a4703101c6a3721018e0e34438062038d4c38984062008704183831c21b8d182018e1a1ce880e3868c6a1018e1034c8706389881ad82031a08b08021c2031c34c1a0e101901c18d080e3518e18d44071c4c6b51a0c713
|4=>0x6386860e9070406343882a2038e1a18635080c7081a1c484063840d500c407143473f100c70d0ec0604062039b1a184040658106062038a1a38604062038e1af87031a21e87781018e1a1c43b080c4010e35204062038e1ae82031c34307661018e1a18428080c7081a60c880638687
|5=>0x1c2008d30203831a39f88080c7071a90407063868c1a1018e100439b101018e1a183b01c0c40714351880e0c6a31c30404063838d3c101880e2870d0c1c18e10046a3101018e2c3410d080c4071c6c2031a2080e0e58684062050e2c1c20310046861c10188201c10e0e0c6a310f4404
|6=>0x70d101038310103831c3430e1a101880e28687080c708023440706389880e0c70d0c304040638687601c203
|_=>0
def sO:Nat→Nat→Nat
|4,0=>0xa50154005
|5,0=>0x3258c362f58b762c58ab629589f62658936235887620587b61d586f61a58636175857614584b611583f60e583360b5827608581b605580f6
|6,0=>0x26c7995e5f6961e517929e4468f5e3678bde287885e1a784de0c7815dfe77dddf077a5de2776ddd47735dc676fddb966cd9ad6699d9f7661d917629d8465f5d7675bdd687585d5a754dd4c7515d3e74ddd3074a5d22746dd147435d0673fdcf873c5cea738dcdc73598cf7
|7,0=>0xc29f037bee2f56bb9ee86b822d88b45eca7b0debb8ad1ead7a99e9e8a5de907a25e8279ea2737
|8,0=>0xc95f1e7c5df116
|9,0=>0x32c6
|_,_=>0
def wAt:=mkWire dB 66 188 0xfffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 7 14
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 7 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x4041c211a1d101d5c23181d26351c111c1d1c211a290e211a591c1d1c210e211c3504041a1d1c211a111c211c1d101d301c0c110c211c3502081c211c1d1a1d08f90c2b1c35101d1a391c211a1d101d3a0f08c10c1f1c351a391a1d1c29101d0c211c351a1d1c1d0c111c351a211c215c20181d26351c11800f182126351c11
|1=>0x48202c351c1d181d26351c1108690c231c350c111c351c21481f2c351c1d02351c210e21203b1a210e211a391a210e210c1f1a391a211c111a1d101d044d1c111a1d1c211a290e21301f02351c211a39021f1c211ab5021f1c21181f46391a111a1d1c111a2108c10c1f1c351a211a1d101d48232c351c1d301f0c110c211c35
|2=>0x101d0c2b1c35101d461d46211a1110c10c1f1c351a591c1d1c2148200c1d1c35301f0c211c350c110c1d1c35181f26351c11021f1c211a211a5a1c1d1c2146291a11101d1c111a29101d1a4d26211c1108c10c1f1c35180f26351c11301c02351c211ade26211c11302302351c210c231a391a21180f46391a11180f26351c11
|3=>0x1c3502351c21463b1a112c351c1d26351c11021d1c210c1f1c351a11101d46391a112c371c1d1c35101d1a111c211a1d1c1d1c29101d1c1d1a211c1d101d1c351c211a1d1a2146211a110c1d1c3504231a1d180f0c111c3504041a1d1c21301f02351c211c8e1a11101d0c110c1f1c351c351c29101d1c351a1d1c1d1c8d1a11
|4=>0x1c35101d1c211c110c111c350c1f
|_=>0
def oO:Nat→Nat→Nat
|5,0=>0x2020f107803841c00d106803041800b1050824412008104001c40e007003081800a204102000c406003001800c00600210088004
|6,0=>0xd43689b38d966c83629b08d7e6bc35c9ad8d666b30581ab4d5a0aa3539a90d426a104f1a7813669b04c1a54d2468f3461a301126863419a00d0007d33d19dcce867133881c40dc66b3341994cca06232f9970cb265632b014cca064d3268128c8e6443
|7,0=>0x2024ff27e93ec9f24f727a93cc9e24ef27693ac9d24e7272938c9c24df26e936c9b24d72
|8,0=>0x830c146083031
|9,0=>0x1070
|_,_=>0
def PO:=mkPO wAt oP oO 16 7 127 13
def pmP:Nat→Nat
|0=>0xff00e600e300e200bf00a7007f006c003f00370030002c00280027002600210020001e00180017001300120010000c000a0009000800060004000300020000
|1=>0x8000603d503f50375013403f280628011a3f1a12123b103f1003083f082f042002bf023f023d021f020001bf
|_=>0
def pmB:Nat→Nat→Nat
|5,0=>0x3cd00f0010050041cf00a00f0008403c30090000000113cf
|6,0=>0x1d5d21660d64c63451402c200f543140d400405117970c0b8871a0015506290002498450083c104300328d01d8c5
|7,0=>0x7d7bdbcdfb0c95faa26f2b4eae7d20c70
|8,0=>0x5e4a19
|9,0=>0x17
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 6 (j%128);fld (pmP (k/32)) 16 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_179 8 roots_179 ops++addP pm 1 dom_59 7 roots_59 ops++addP pm 2 dom_155 7 roots_155 ops++addP pm 3 dom_171 7 roots_171 ops++addP pm 4 dom_185 7 roots_185 ops++addP pm 5 dom_178 7 roots_178 ops++addP pm 6 dom_51 5 roots_51 ops++addP pm 7 dom_147 5 roots_147 ops++addP pm 8 dom_163 5 roots_163 ops++addP pm 9 dom_169 5 roots_169 ops++addP pm 10 dom_177 5 roots_177 ops++addP pm 11 dom_43 4 roots_43 ops++addP pm 12 dom_57 4 roots_57 ops++addP pm 13 dom_139 4 roots_139 ops++addP pm 14 dom_153 4 roots_153 ops++addP pm 15 dom_161 4 roots_161 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_187 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_179 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_59 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_155 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_171 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_185 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_178 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h6;exact cpcs (by decide +kernel) lowS_51 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h7;exact cpcs (by decide +kernel) lowS_147 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h8;exact cpcs (by decide +kernel) lowS_163 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h9;exact cpcs (by decide +kernel) lowS_169 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h10;exact cpcs (by decide +kernel) lowS_177 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h11;exact cpcs (by decide +kernel) lowS_43 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h12;exact cpcs (by decide +kernel) lowS_57 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h13;exact cpcs (by decide +kernel) lowS_139 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h14;exact cpcs (by decide +kernel) lowS_153 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h15;exact cpcs (by decide +kernel) lowS_161 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_179 8 s (0,roots_179.map (·&&&dom_179)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_187 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_179 h
def symsG:List (List (Nat×Nat)):=[[(0xffffffff00000000ffffffff00000000,96)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14),(0xffffffff00000000ffffffff00000000,96)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_187==dom_187)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_187 gM v ys):RunD true dom_187 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_187 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 3 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 32 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 6 i = true) ∧ (∀ i, 48 ≤ i → i < 61 → Z 6 i = true) ∧ (∀ i, 0 ≤ i → i < 22 → Z 7 i = true) ∧ (∀ i, 0 ≤ i → i < 4 → Z 8 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 9 i = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 3 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 32 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 13 48 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 22 0 = true)
  · exact span_ok (by decide +kernel : span (Z 8) 4 0 = true)
  · exact span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := zall.2.2.1
private theorem z6_1 : ∀ i, 48 ≤ i → i < 61 → Z 6 i = true := zall.2.2.2.1
private theorem z7_0 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := zall.2.2.2.2.1
private theorem z8_0 : ∀ i, 0 ≤ i → i < 4 → Z 8 i = true := zall.2.2.2.2.2.1
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := zall.2.2.2.2.2.2
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_187 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact (if h : i < 48 then z6_0 i (Nat.zero_le i) h else z6_1 i (by omega) hi)
  · exact z7_0 i (Nat.zero_le i) hi
  · exact z8_0 i (Nat.zero_le i) hi
  · exact z9_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD true dom_187 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_187 roots_187 goal_187 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_187
theorem lowS_187:Lower true dom_187 roots_187 goal_187 10:=S_187.noCircuit
def isoMvS_195:List (Nat×Nat):=[(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xffffffff00000000ffffffff00000000,96)]
theorem lowS_195:Lower true dom_195 roots_195 goal_195 5:=lower_iso_b isoMvS_195 (by decide +kernel) lowS_51
def isoMvS_225:List (Nat×Nat):=[(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff0000ffff0000ffff0000,112),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]
theorem lowS_225:Lower true dom_225 roots_225 goal_225 5:=lower_iso_b isoMvS_225 (by decide +kernel) lowS_51
def isoMvS_226:List (Nat×Nat):=[(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff0000ffff0000ffff0000,112),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)]
theorem lowS_226:Lower true dom_226 roots_226 goal_226 5:=lower_iso_b isoMvS_226 (by decide +kernel) lowS_54
namespace S_227
def pG:List (Nat×Nat):=[(1,33),(1,129),(2,34),(2,66),(2,130),(3,35),(3,67),(3,131),(32,33),(32,34),(32,160),(64,66),(64,192),(65,67),(65,97),(65,193),(96,97),(96,98),(96,224),(128,129),(128,130),(128,160),(128,192)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x7fffff
def xsM:=roots_227.map (·&&&dom_227)
def gM:=goal_227&&&dom_227
def NN:Nat→Nat
|6=>1
|_=>0
def HT:Nat→Nat→Nat
|6,0=>0x67c1b
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0000000f0000000f0000000f00000000000000000000000000000000f0000000f00000000000000000000000f0000000f0000000000000000f000000000000000f000000000000000f000000000000000f00000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000ca0000000a0000000a0000000a0000000a0000000a0000000a0000000a
|_,_=>0
def sP:Nat→Nat
|0=>0x4688
|_=>0
def sO:Nat→Nat→Nat
|6,0=>5
|_,_=>0
def wAt:=mkWire dB 5 228 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 3 3
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 3 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|_=>0
def oO:Nat→Nat→Nat
|_,_=>0
def PO:=mkPO wAt oP oO 8 3 7 1
def pmP:Nat→Nat
|0=>0xf0
|_=>0
def pmB:Nat→Nat→Nat
|6,0=>1
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 1 (j%128);fld (pmP (k/32)) 4 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_163 5 roots_163 ops++addP pm 1 dom_195 5 roots_195 ops++addP pm 2 dom_225 5 roots_225 ops++addP pm 3 dom_226 5 roots_226 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_227 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_163 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_195 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_225 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_226 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_163 5 s (0,roots_163.map (·&&&dom_163)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_227 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_163 h
def symsG:List (List (Nat×Nat)):=[[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_227==dom_227)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_227 gM v ys):RunD true dom_227 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_227 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 6 i = true) := by
  exact span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := zall
theorem checked (s:Nat) (hs:s≤6):∀ i<NN s,bar dom_227 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z6_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 4=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤6) (h:RunD true dom_227 gM s xsM):False:=by
  have hmin:4≤s:=by have hl:=run_len h;change 5≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_227 roots_227 goal_227 7:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_227
theorem lowS_227:Lower true dom_227 roots_227 goal_227 7:=S_227.noCircuit
def isoMvS_234:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff0000ffff0000ffff0000,112),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_234:Lower true dom_234 roots_234 goal_234 7:=lower_iso_b isoMvS_234 (by decide +kernel) lowS_115
def isoMvS_194:List (Nat×Nat):=[(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xffffffff00000000ffffffff00000000,96)]
theorem lowS_194:Lower true dom_194 roots_194 goal_194 4:=lower_iso_b isoMvS_194 (by decide +kernel) lowS_50
theorem lowS_203:Lower true dom_203 roots_203 goal_203 6:=lower_slice_b [(0xa0a0000000000000a0a0000000000000a0a0000000000000a0a,8,9),(0xf000000000000000f000000000000000f000000000000000f00,1,9)] (by decide +kernel) lowS_194
theorem lowS_233:Lower true dom_233 roots_233 goal_233 6:=lower_slice_b [(0x30000000300000003000000030000000300000003000000030000000300,1,9),(0x30300000303000000000000000000000303000003030000000000000000,8,72)] (by decide +kernel) lowS_161
def isoMvS_202:List (Nat×Nat):=[(0xffffffffffffffff0000000000000000,64),(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_202:Lower true dom_202 roots_202 goal_202 5:=lower_iso_b isoMvS_202 (by decide +kernel) lowS_51
def isoMvS_232:List (Nat×Nat):=[(0xffffffff00000000ffffffff00000000,96),(0xffff0000ffff0000ffff0000ffff0000,112),(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0,60),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_232:Lower true dom_232 roots_232 goal_232 4:=lower_iso_b isoMvS_232 (by decide +kernel) lowS_43
namespace S_235
def pG:List (Nat×Nat):=[(1,9),(1,33),(1,129),(2,34),(2,66),(2,130),(3,11),(3,35),(3,67),(3,131),(8,9),(8,72),(10,11),(10,42),(10,74),(10,138),(32,33),(32,34),(32,160),(40,41),(40,42),(40,104),(40,168),(64,66),(64,72),(64,192),(65,67),(65,73),(65,97),(65,193),(96,97),(96,98),(96,104),(96,224),(128,129),(128,130),(128,160),(128,192),(136,137),(136,138),(136,168),(136,200)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3ffffffffff
def xsM:=roots_235.map (·&&&dom_235)
def gM:=goal_235&&&dom_235
def NN:Nat→Nat
|3=>1
|4=>0x17
|5=>0xbc
|6=>0x1a6
|7=>0x9b
|8=>0x12
|9=>1
|_=>0
def HT:Nat→Nat→Nat
|3,0=>0x68ce5
|4,0=>0xe4dced0ddec52e7ad2cd962998be988b520805ba7ef8d6b755623814a2db452d840e073ec793ea4e3882d26f1b1c6f115cfd15975149a7082aa
|5,0=>0x7badc7b3407ab8a77536773dd71e906ddd16dc276d8806d4d96c5586be12683d567c766649b640c563dd261e9260c1160ac66012e5ee455eab05e1685dc1f5ba6d59f805973f549e054848506c74ec884ea784bfbb4b71e4b6c448b9947416458fb4280441b6d40d663fe683ebc03e8bf3cd333b1713adc83ab293a77b38df0358b634f6f33f863363a317fa30b0a3078d301812ff6c2f12c2e8dc2db362d8622cb572c8062bcdc2b09b2a9c52a446291df29119281a327a1f26cd92443923fec2388221aad208d720410201241f4361e7941e0971df901d9621bb031b4821b3361ad751ad201a9ce1a94c18c8c18c0318bdf165bd143c813b5c1360512d3712aa412a4811ca5109b90e8970e59a0b3530adf20a94d0a5c009a75097f60958007eb8074df05bd7042d1040ca03adf03680035b30323202fbe02d670234200255
|5,1=>0xfb40df9212f2ac3f0321e9b7ee789adffbddd675db303d4acbd1528d13cbce6ebcce1ec8aa8c3707c194cbdff7bd196bd162b5306b4039b3ffab2dfab26c3addccac815abc3dabbcaaba84ab4d5aabcea9586a7347a7250a69eea436da3d32a2cd3a29ab9ffda9e0859ca679c11e9be159996998e0896f1b90db6907238e876899f7889b7887d18436b81340805977f2777d6307c1ba
|6,0=>0x30dc6304a4300b92f65c2e8642e6752e09c2db862cff02cb572b7d02b4a12ac822ab6d2915a28e6b28303280e1276222717c26f7226913267bb267a62661125af12587c2587a2514224dc52412c24000238ab236a6232aa2328421ca221a2420f4f20aee1ffed1f36c1e7f31e2a71dd591d9d81d7c41d5031d35e1ce821c58e1c2181bda91ba1e1b7c819bdf19a04197f019210189651850f17de317cc417c0317a75179f71729e1721316d05165bd16406154db14928148581472d14493141b013b5c13a7213a49133d0130e912f4e12e4812d3712cf812aee129f4117d611598109b91017e0fba60fa6d0f9810efaa0e76f0e59a0e47c0ddcc0dcb90d6fe0d4550d3a80cf2e0cad90c24b0b7790a5b20a27a0a1260960109595083c707f2b07c0e0604205a46057a2043a604278040ca03946037be03325029d5013e500508
|6,1=>0x6e9a26e7aa6e0b56cd476ca286bffe6b46d6afef6afd86ad2e6a7516a4806a42f695ce68e1c680b166f4d649076480063c1d635e06219f61fc9617a3616ec6100760c655f7f95eb395e6cf5e5f95e4035cf8b5cc6d5cc4a5cbce5c5a35c0075bd115b56c5b4ca5af3d5ac00585ba583765701c567885610b560d555e2755a7b5515754fbc54cfb54bf1548e9546fb546c453929538fb533fa5330352cf25110850f77504ff504704e97f4e0014dc614da234d35d4cbbe4b7d24aa9f4a59448e0648d08489f947fd646f4b46c8646afa467d8464f3463cf45450444e54445f434a6431d44317742f2842ccd4226d42096416ca412513ec1d3dec43d6213cff43c86d3c0e53be393bd603bd4c3bb2f3b9a13b20d39f25398e2381ff364df363c73639e358dd34a703477c3473d3421533f0733e1433cd3334e13269f3163831136
|6,2=>0xbf8c6bf180be480bd273bce68bb4cdba2f1ba07db999fb7973b559ab5325b525db3437b27dfb2257b06a0af707ae066adefeadcc8ad46dacfbdac9f2ac72dac373abef8ab6eaaa423a8d3da775ba7347a6defa5682a4d45a39d9a2b9da24f1a1d90a03869f94e9f65c9e4e59bf699b92c997b7993c7987369863e97fff97cc597c319739e96f1b96be19692995b5695705952ff9410893fab93a1192c2e9212f917ba908918f1458ec748de518d6358d1348d0cf8d0758cdf98cb358c7b78c4848c1af8a6e98a60f899f7887d1883da882a986fbe866858660f859bc855e48529d84ef784da88499d82c9d8081c7f6707e4cb7c1af7bf177ba997ad0779fc379a9c795d579373787827864977bee770bc76e4676bda7695e7602a75dac75ab0759717404072c55727d67256871fba719e0704e6700596fcce6f8ce6f4636f3f5
|6,3=>0xf3fa5f2b83ed5a5ecd60e9b7ee7f69e7ea5e349ae348be2d68de638de062dd7afdd655d9c35d990bd7be6d6453d528dd5093d4cc7cd1a0cb30dcb252c9fecc9a81c8f50c88f7c85eac85bcc64fec53f5c4aafc455fc3f4dc21dac2185c0935
|7,0=>0xa65b3a59489ffef9d8e69c22798c27974a78e5958e0298d1b08ca078b88c8a5c6892488688b846a07faee7fa487e6d27e0f87d90d7d4ed7bf1778a5e7817a73e1c73b1d71f237004d6ee8f6eda36e4696dce76bb4669dc868854672dc6452463876636976219f618c95faa15ea745d5145c5e05c39757cd05580e540fe53733509784a68948eb847ce745fe0458dc43ee64338441ab0415bc411e841156410ab3fd043891e386903845937e0535835305342f2b52eb3e2e8b32dee12dbb82db872be292b7772985a27a6d26c52267a926464254e323fe22364222e1022cc621abc211d9210a51ea931e14c1cab919a5618f9f168de1614f15d60158601439c13cb2136c8134261150d10833104fc0f1280e59a0ca6c0bbee0b6080abb60979908ddf083560722d06859062ee05a5e0552f04e7b04e4d03e38020d401c15017fd
|7,1=>0xfed21f39a6ecebad77c2d6a89d5093d2644cff88cd438cbb2ecac09c8da1c6caac4aafc2326c1f83bf2a0badbab94e7b90cab4fcbb4d5baf707ab37daac07a775ba6e33
|8,0=>0xfffdac058dbe799afa9aa5be09bef088bd08778d84e9580ba37ccdc51d3d43ee634b522ff102a7b4122bc019d0
|9,0=>0xfffda
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f00000f0f00000f0f00000f0f00000a0a00000a0a00000a0a00000a0af0c00000f0c00000f0c00000f0c00000f0c00000f0c00000f0c00000f0ce0e00000e0e00000e0e00000e0e00000e0000000e0000000e0000000e00f0f00000f0f000000000000000000000f0c00000f0c0000000000000000a0a00000a0a00000a0a00000a0a00000a0a00000a0000000a0a00000a00a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0af0f00000c0c00000f0f00000c0c00000f0f00000c0c00000f0f00000c0c0000000000000000000000000000000030300000c0c0000030300000c0cf0f00000f0f00000f0f00000f0f00000f0c00000f0000000f0c00000f00f0f00000f0f000000000000000000000f0f00000f0f000000000000000000000000f0f0000000000000f0f0000000f00000f000000000f00000f0050500000505000005050000050500000505000005000000050500000500f0f00000f0f00000f0f00000f0f00000000000000000000000000000000f0f0000000000000f0f0000000000000f0f0000000000000f0f00000000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0cf0f00000f0f00000a0a00000a0a00000f0e00000f0c00000a0a00000a00
|0,1=>0xf0f00000f0f00000f0f00000f0f00000f0f0000000000000f0f00000000e0e00000e0e00000e0e00000e0e00000e0e00000e0e00000e0e00000e0ef0f00000c0c00000f0f00000c0c00000a0a0000080800000a0a00000808f0f00000f0f00000f0f00000f0f00000f0f000000000000000f00000000f0f00000f0f00000a0a00000a0a00000f0f00000f0f00000a0a00000a0ae0e00000e0e00000e0e00000e0e00000e0e00000e0e0000000000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000000000000000000000000000000f0f00000c0c00000f0f00000c0c30300000c0c0000030300000c0c0000030300000c0c0000030300000c0cf0f00000f0f00000f0f0000000000000f0f00000f0f00000f0f00000000f0f00000f0f00000f0f00000f0f00000f0000000f0000000f0000000f00f0000000f0f00000f0000000f0f00000f0000000f0f0000000000000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f00f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000c0c00000c0ce0e00000e0e00000e0e00000e0e00000e0e0000000000000e0e00000000f0f00000a0a00000f0f00000a0a00000f0f00000a0a00000f0f00000a0a
|0,2=>0x30300000303000003030000030300000202000002020000020200000202f0f00000f0f000000000000000000000f0f00000f0f0000000f000000000000000000000000e0e00000e0e000000000000000000000e0e00000e0ee0e00000e0e00000e0e00000e0e00000e0a00000e0a00000e0a00000e0a00000000000000000000000000000000f0f0000000000000f0f00000c0c00f0000000f000000000000000f0000000f0000000f000000000000000af0f00000f0f00000f0f00000a0a00000e0e00000e0e00000e0e00000a0ae0e00000e0e00000e0e0000000000000e0e00000e0e00000e0e00000000505000000000000050500000505000005050000000000000505000005005050000050500000505000005050000050e0000050e0000050e0000050e3030000030300000303000003030000030c0000030c0000030c0000030cf0f00000f0f00000f0f00000a0a00000f0000000f0000000f0000000a00f0f00000f0f00000e0e00000e0e00000f0000000f0000000e0000000e00f0f00000f0f00000f0f0000000000000f0000000f0000000f0000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0000000f0f00000f00f0f00000f0f00000f0f0000000000000c0c00000c0c00000c0c00000000
|0,3=>0xc0c00000c0c00000f0f00000f0f00000c0c00000c0c00000f0c00000f0c0000000000000000f0000000f0f000000000000000000000f0000000f0ca0a0000000000000f0f0000000000000a0a0000000000000e0e0000000050500000505000005050000050500000505000005050000000000000000f0f00000f0f00000f0f00000f0f00000c0c0000000000000c0c00000000f0f0000000000000f0f0000000000000e0e0000000000000e0e00000000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000f0f00000c0c00000000f0f0000000000000f0f0000000000000f0e0000000000000f0ef0f0000030300000f0f0000030300000f0f0000030300000f0f00000000303000000000000030300000000000003030000000000000303000000000000000000000000c0c00000c0c000000000000000000000c0c00000c0c0000000000000000f0f00000f0f000000000000000000000f0000000f00f0f00000f0f00000f0f00000f0f00000f0c00000f0c00000f0c00000f0cd0d00000d0d00000d0d00000d0d00000d0c00000d0c00000d0c00000d0cf0000000f0000000f0500000f0500000f0000000f0000000f0500000f00f0f00000000000000000000000000000f0f000000000000000f00000000
|0,4=>0xc0c00000c0c00000c0c00000c0c00000c0c0000080800000c0c00000808f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000f00000000f0f00000f0f00000c0c00000c0c00000f0f00000f0f00000c0c00000c0cf0f0000000000000f0f0000000000000a0a0000000000000e0e00000000a0e00000a0e00000a0e00000a0e00000a0e00000a0e00000a0e00000a0ea0a00000a0a00000a0a00000a0a00000a0a00000a0e00000a0a00000a0ea0a00000a0a00000e0e00000e0e00000a0a00000a0a00000e0e00000e0ef0f00000c0c00000f0f00000c0c00000f0f00000c0c00000c0c00000c0cf0300000f0300000f0300000f0300000a0200000a0200000a0200000a02e0e00000a0a00000e0e00000a0a00000e0e00000a0e00000e0e00000a0e00b0000000b0000000b0000000a0000000b0000000b0000000b0000000a000000000000000000000000000000000000000000000000f0f00000c0c0000000000000000000000000000000000f000000000000000f00000000c0c00000c0c00000c0c00000c0c00000c0000000c0000000c0000000c000000000000000000f0f00000f0f000000000000000000000f0c00000f0cf0500000f0500000f0500000f0500000f0400000f0400000f0400000f04
|0,5=>0xf0f00000f0f00000f0f00000f0000000f0c00000f0c00000f0c00000f00f0f00000f0f00000f0f00000f0f00000f0400000f0400000f0400000f040000000000000000f0f00000f0f000000000000000000000f0f00000f0cf0f00000f0f00000f0f00000f0f0000000f0000000c0000000f0000000c00000000000000000000000000000000f0f00000f0f00000f0f00000c0c0000000000000000000000000000000000c0000000c0000000c0000000c30300000303000003030000030300000300000003000000030000000300b0b00000b0b00000b0b00000b0b00000b0000000b0000000b0000000b0050500000505000005050000050500000505000005040000050500000504f0f00000f0f00000f0f00000f0f00000f0000000f000000000000000f00f0f00000f0f00000f0f00000f0f0000030300000c0c0000030300000c0cf0f00000f0f00000f0f00000a0a00000f0f00000f0f00000f0f00000a0a0000000000000000000000000000000000e0000000e0000000e0000000ef0f00000f0f00000f0f0000000000000a0a00000a0a00000a0a00000000d0d00000c0c00000d0d00000c0c00000d0d00000c0c00000d0d00000c0c50500000505000005050000050500000500000005000000050000000500
|0,6=>0x50500000505000000000000000000000500000005000000000000000000f0f00000f0f000000000000000000000f0f00000f00f0f00000f0f00000f0f00000f0f00000a0e00000a0e00000a0e00000a0e30300000303000003030000030300000303000003030000000000000000505000005050000050500000505000005050000050500000505000005005050000040400000505000004040000050500000404000005050000040400000000e0e0000000000000e0e0000000000000e0e0000000000000e0e30300000303000003030000000000000303000003030000030300000000f0f00000f0f00000f0f00000f0f0000080c0000080c0000080c0000080cc0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000808f0f00000f0f00000f0f00000f0f0000000c0000000c0000000c0000000ca0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a00f0000000f0500000f0000000f0500000f0000000f0400000f0000000f04f0f00000e0e00000f0f00000e0e00000f0f00000e0e00000f0f00000e0e3030000000000000303000000000000030300000c0c0000030300000c0cc0c00000c0c00000c0c00000c0c00000c0c00000c0000000c0c00000c00
|0,7=>0x50500000505000005050000050500000501000005000000050100000500a0a0000000000000a0a00000a0a00000a0a0000000000000a0a00000a00f0c00000f0000000f0c00000f0000000f0c00000f0000000f0f00000f00f0f00000f0f00000f0f00000f0f00000e0e00000e0e00000e0e00000e0ea0a00000a0a00000f0f00000f0f00000a0a00000a0a00000f0a00000f0a00f0000000f0000000f0000000f0000000f0000000f0000000e0000000ef0f00000f0f00000f0f00000f0f00000f0500000f0000000f0500000f00c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000000f0f00000f0f00000f0f00000f0f000000000000000000000f0f00000000f0f00000f0f00000f0f00000f0f00000f0000000f0000000f0f00000f00f0f00000f0f000003030000030300000a0a00000a0a00000202000002020000000000000000f0f00000f0f000000000000000000000f0f00000000f0000000f0000000f0000000f0000000f0000000f0400000f0000000f04f0f0000050500000f0f0000050500000f0f0000050000000f0f0000050000000000000000000000000000000000f0e00000f0e00000f0e00000f0ef0f0000000000000f0f0000000000000f0e0000000000000f0e00000000
|0,8=>0x40400000404000004040000040400000404000004040000040400000404f0f00000f0f00000e0e00000e0e00000f0f00000f0f00000e0e00000e0ef0f00000f0f00000f0f0000000000000f0f00000f0f00000c0c00000000a0a00000a0a00000a0a00000a0a00000e0e00000e0e00000e0e00000e0ef0f00000f0f00000f0f00000f0f00000000000003000000000000000300f0f00000a0a00000f0f00000a0a00000e0e00000a0a00000e0e00000a0a30300000303000003030000030300000303000003030000030300000202f0f00000f0f00000f0f00000f0f00000c0f0000000000000c0f00000000f0f00000f0f00000c0c00000f0f00000f0000000f0000000c0000000f005050000000000000d0d00000c0c000005050000000000000d0d00000c0ca0a00000a0a00000a0a00000a0a00000a0a00000a0200000a0a00000a0200000000000000000000000000000000f0f00000f0c00000f0f00000f0cf0f00000f0f00000f0f00000f0f0000000f0000000f0000000f0000000a00000000f0f0000000000000f0f0000000000000a0a0000000000000a0aa0a00000e0e00000a0a00000e0e00000a0a00000e0e00000a0a00000e0ea0a00000a0a00000a0a00000a0a00000f0f00000e0e00000f0f00000e0e
|0,9=>0x3030000030300000101000001010000030300000303000001010000000000f0000000f00000000000000000000000f0000000f0000000e0000000e30300000303000003030000030300000303000003030000010100000000f0f00000f0f00000f0f00000f0f0000000e0000000e0000000e0000000ef0f00000f0f00000f0f00000e0e00000000000000000000000000000000f0f00000f0f000003030000000000000f0f00000f0f00000303000000000000000000000000f0f00000f0f000000000000000000000f0a00000f0a00c0000000c0000000c0000000c0000000c0000000c0000000c0000000cf0f00000f0f000000000000000000000f0f00000f0c000000000000000000000000f0f0000000000000f0f0000000000000e0e0000000000000e0e00e0000000e0000000e0000000e0000000e0000000e0000000e0000000ef0f00000f0f00000f0f00000f0f00000000000000000000000f0000000000000000000000000000000000000000f0f00000f0f00000f0f00000e0e1010000010100000000000000000000010100000f0f000000000000000000f0000000f0000000f0000000e0000000f0000000f0000000f0000000e0000000000000000000000000000000000f0000000f0000000f0000000a
|0,10=>0x30300000303000003030000030300000302000003020000030200000302f0000000f0000000f0300000f0000000f0000000f0000000f0300000f00f0f00000f0f00000f0f00000c0c00000f0f00000f0f00000f0f00000c0cf0000000f0000000f0500000f0400000f0000000f0000000f0500000f0400000000c0c0000000000000c0c0000000000000c0c0000000000000c0cf0f00000f0f00000f0f00000f0f00000f0000000f0400000f0000000f04f0f00000f0f00000f0f00000f0f000000000000000c000000000000000cc0c0000000000000c0c0000000000000c0c0000000000000c0c00000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000a0a00000a0a30300000f0f0000030300000f0f0000030300000c0c0000030300000c0c00000000505000000000000050500000000000005000000000000000500c0c00000c0c00000f0f00000c0c00000c0c00000c0c00000f0f00000c0cf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0000000f00000000000000000000000000f0f00000000000000000000000000000f0030300000f0f00000000000000000000030000000f0f000000000000000000000000000000000000000000000000f0f0000040400000f0f00000404
|0,11=>0xf0f00000c0c00000f0f00000c0c00000f0f00000c0c0000000000000000f0f00000f0f00000f0f00000f0f0000000000000c0c0000000000000c0cf0f0000000000000f0f0000000000000f0f00000c0c00000f0f00000c0c0000000000000000000000000000000030300000000000003030000000000000000f0f0000000000000f0f0000000000000c0c0000000000000c0cf0f00000c0c00000f0f00000c0c00000f0000000c0000000f0000000c00f0f00000f0f000003030000030300000f0000000f000000030000000300f0f00000f0f00000f0f00000f0f00000a0a00000a0a00000e0e00000e0e00000000f0f0000000000000f0f0000000000000f0a0000000000000f0a00000000f0f0000000000000e0e0000000000000f0f0000000000000e0ef0f00000f0f00000f0f00000f0f00000f0000000f0000000a0000000a0000000000000000000000000000000000e0e00000e0e00000e0e00000e0ef0f00000f0f00000f0f00000f0f00000f0a00000f0a00000f0a00000f0af0f00000f0000000f0f00000f0000000f0f00000f0000000f0f00000f0000f0000000f0000000e0000000e0000000f0000000f0000000e0000000ef0f00000f0f0000000000000f0f00000f0000000f000000000000000f00
|0,12=>0x5050000050500000505000005050000050500000505000005050000000000000000f000000000000000f000000030000000f000000030000000f00a0a00000a0a00000f0f00000e0e00000a0a00000a0a00000f0f00000e0e10100000101000001010000010100000101000001010000000000000000f0f0000000000000f0f00000e0e00000f0f0000000000000f0f00000e0e00f0000000f0000000f0000000f0000000f0000000f0000000a0000000ad0d00000d0d00000d0d00000d0d00000d0d00000c0c00000d0d00000c0c5050000050500000505000004040000050500000505000005050000040430300000f0f0000030300000f0f0000030000000f000000030000000f00f0f00000f0f00000f0f00000f0f00000f0f00000f0c00000f0f00000f0c00000000f0f0000000000000f0f0000000000000f0c0000000000000f0c10100000101000001010000010100000100000001000000010000000100f0f00000a0a00000f0f00000e0e00000f0f00000a0a00000f0f00000e0ef0000000f0000000f0000000f0000000f0f00000f0c00000f0f00000f0c0000000000000000f0f00000c0c000000000000000000000f0f00000c0c00000000000000000000000000000000f0f0000000000000f0f00000000
|0,13=>0xf0f00000000000003030000000000000f0f000000000000030300000000c0c0000000000000c0c0000000000000c0c0000000000000f0f000000000000000000000000000000000000000080800000c0c0000080800000c0cf0f00000f0f00000f0f00000f0f00000b0000000b0000000b0000000b0000300000003000000030000000300000002000000020000000200000002c0f00000c0c00000c0f00000c0c00000c0f00000c0c00000c0f00000c0cf0f00000f0f00000f0f00000f0f00000a0a00000e0e00000a0a00000e0ea0a00000a0a00000f0f00000f0f00000a0a00000a0a00000e0e00000e0ec0c0000000000000c0c0000000000000c0f0000000000000c0f00000000f0f00000f0f00000f0f0000000000000f0f00000f0f00000f0000000000f0000000f0f00000f0000000f0f00000f0000000f0c00000f0000000f0cf0000000f0f000000000000000000000f0000000f0f000000000000000000000000000000000000000000000000404000004040000040400000404c0c00000f0f00000c0c00000f0f00000c0c00000f0f0000000000000000f0f00000f0f0000000f0000000000000f0f00000f0f0000000f000000000000000000000000000000000000000000f0000000c0000000f0000000c
|0,14=>0xf0000000f0000000f0000000a0000000f0000000f0000000f0000000af0f00000f0f0000000000000f0f00000c0c00000c0c0000000000000c0c0000000000000000f0f00000f0f000000000000000000000f0f00000c0cf0f00000f0f0000000000000f0f00000f0f00000f0f0000000000000a0af0f00000f0f00000f0f00000f0f00000f0e00000f0e00000f0e00000f0ef0f00000f0f00000f0f00000f0000000f0f00000f0f00000f0f00000f0000000000000000000000000000000000d0d00000c0c00000d0d00000c0cf0f00000f0f000003030000030300000f0f00000f0f0000030000000300f0f00000f0f00000f0f00000f0f00000f0f0000000c00000f0f0000000cc0c00000c0c00000c0c00000c0c00000f0f00000f0f00000f0f00000c0c50500000505000005050000050500000505000005050000040400000404f0f00000f0f00000c0c00000c0c00000f0f00000f0f00000f0f00000c0c00000000000000000000000000000000004000000040000000400000004c0c00000f0f00000c0c00000f0f00000c0c00000f0c00000c0c00000f0cf0f00000f0f000005050000000000000f0f00000f0f0000050500000000f0000000f0000000f0000000f0000000f0400000f0400000f0400000f04
|0,15=>0xc000000000000000cf0300000f0300000f0300000f0300000f0200000f0200000f0200000f02a0000000a0000000a0000000a0000000b0000000b0000000b0000000b0000f0000000f0000000f0000000f0000000a0000000a0000000a0000000af0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000050500000505000005050000050500000504000005040000050400000504f0f00000f0f00000f0f00000f0f0000000f000000000000000f00000000f0f00000f0f00000f0f00000f0f00000505000000000000050500000000303000003030000030300000303000003030000020200000303000002028080000080800000808000008080000080800000c0c0000080800000c0c00000000000000000000000000000000c0c00000c0c00000c0c00000c0c00f0000000f0000000f0000000f0000000e0000000e0000000e0000000ef0f0000000000000f0f00000f0f00000f0f0000000000000f0f00000f002020000020200000202000002020000020200000a0a0000020200000a0af0f00000f0000000f0f00000f0000000f0c00000f0000000f0c00000f00c0c00000c0c00000c0c00000c0c00000f0f00000c0c00000f0f00000c0c
|1,0=>0x3030000030300000303000003030000030300000000000003030000000000000000a0a0000000000000a0a0000020200000a0a0000020200000a0af0f00000f0f00000c0c0000000000000f0f00000f0f00000c0c00000000f0000000f0000000f0000000f0000000b0000000b0000000b0000000b000000000000000000303000003030000000000000000000003000000030000000000000000000000000000000000f0f00000e0e00000f0f00000e0ef0f00000f0f00000f0f00000f0f00000f0f0000000000000f0f00000c0c50500000000000005050000000000000505000000000000050500000000a0a00000a0a00000a0a00000a0a00000f0f00000f0f00000f0f00000a0af0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00f0000000f0000000f0000000f0000000f000000000000000f00000000f0f00000f0f00000f0f00000f0f00000f0f00000000000003030000000000f0000000f0000000a0000000a0000000f0000000f0000000a0000000af0f0000000000000f0f0000000000000f0f0000000000000f0000000000f0f00000f0f00000f0f00000f0f00000f0000000f0000000f0c00000f0cf0f00000f0f0000000f0000000f00000f0f00000f0f0000000f00000000
|1,1=>0xf0000000c0000000f0000000c0000000f0000000c0000000f0000000c00000000f0f0000000000000f0f0000000000000f000000000000000f000000000000000000d0d00000c0c000000000000000000000d0d00000c0cf0f0000000000000f0f0000000000000f0f0000040400000f0f0000040400000000000000003030000030300000000000000000000030300000000b0b00000b0b00000b0b00000a0a00000b0b00000b0b00000b0b00000a0a1010000010100000101000000000000010100000101000001010000000000000000000000000000000000000000f0f0000000c00000f0f0000000cf0f0000000000000f0f00000c0c00000f0f0000000000000f0f00000c0cc0c00000c0c00000c0c00000c0c00000808000008080000080800000808f0f00000f0f000003030000030300000f0f00000f0f000003030000000000000000f0f0000000000000f0f0000000000000f0f0000000000000a0af0f00000f0f00000f0f00000f0f00000f0f00000e0e00000f0f00000e0e5050000050500000505000000000000050500000505000005050000000000000000303000000000000030300000000000003000000000000000300f0f0000050500000f0f0000050500000f0f0000040400000f0f00000404
|1,2=>0xf0000000f00000000000000000000000f000000000000000000000000f0f00000f0f000000000000000000000a0a00000a0af0f00000f0f000000000000000000000f0f00000f0f0000030300000000f0f00000f0f0000000000000f0f00000f0f00000f0f0000000000000c0cf0f0000000000000f0f0000000000000f030000000000000f0300000000b0b00000b0b00000b0b00000b0b00000b0a00000b0a00000b0a00000b0af0f00000f0f00000c0f00000c0c00000f0f00000f0f00000c0f00000c0cf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0a00000f0a000000000000000000000000000000000000000000000000e0e00000e0ef0f0000000000000f0f0000000000000f000000000000000f0000000000f0000000f0000000f0f00000f0f00000f0000000f0000000f0f00000f00a0a00000a0a00000f0f00000f0f00000a0a00000a0a00000f0f00000a0af0f00000f0f00000f0f00000f0f00000f0f00000f0a00000f0f00000f0ad0d00000d0d00000d0d00000d0d00000d0d00000d0d00000c0c00000c0cf0f00000f0f00000f0f00000f0f00000505000004040000050500000404f0f00000f0c00000f0f00000f0c00000f0f00000f0c00000f0f00000f0c
|1,3=>0xf0f00000f0f00000f0f00000000f0f00000f0f00000f0f00000f0f00000404000004040000040400000404000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000005050000040400000505000004043030000030300000303000003030000030300000303000003030000000000000000000000000000000000000000f0f00000f0f00000f0f00000a0a50500000505000005050000050500000505000000000000050500000000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000f0f00000c0cf0000000f0000000f0000000f0000000f0f00000f0f00000f0f00000f00c0c00000f0f00000c0c00000f0f00000c0000000f0000000c0000000f00c0f00000c0f00000c0f00000c0f00000c0e00000c0e00000c0e00000c0ef0f00000f0f0000000000000f0f00000f0f00000f0f0000000000000f0000000000000000005050000040400000000000000000000050500000404f0400000f0400000f0400000f0400000f0400000f0400000f0400000f04f0f00000f0f000005050000050500000f0f00000f0f00000500000005000000000000000000c0c00000c0c000000000000000000000f0f00000c0c
|1,4=>0xf0f0000050500000f0f0000050500000f0f0000050500000f0f000000008080000080800000808000008080000080c0000080c0000080c0000080cf0f0000040400000f0f0000040400000f0f0000040400000f0f0000040420200000a0a0000020200000a0a0000020200000a0a0000020200000a0af0f00000f0f000000000000000000000f0000000f0f000000000000000000000000c0c0000000000000c0c0000000c00000c0c0000000c00000c0cf0f0000000f00000f0f0000000f00000f0f0000000c00000f0f0000000cf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000e0e00000e0e000000000000000000000000000000000000000040400000000000004040000000000000000505000005050000000000000000000005050000000000f0000000f0000000f0000000f0000000f0000000c0000000f0000000c0000000000000000000000000000000030300000303000003030000000000000000f0f0000000000000f0f0000000000000f0f0000000000000000f0f00000f0f000003030000030300000f0f00000f0f0000020200000202f0300000f0300000f0300000f0300000f030000000000000f030000000010100000101000001010000010100000101000000000000010100000000
|1,5=>0xf0f00000f0f00000f0f00000f0f0000030000000f000000030000000f00f0f00000f0f00000f0f00000f0f00000f0300000f0000000f0300000f0000000000000000003030000000000000000000000000000030300000000f0f00000c0c00000f0f00000c0c00000f0f0000080800000f0f00000808c0c00000c0c00000c0c00000c0c00000c0c0000000000000c0c00000000f0f00000f0f00000f0f00000f0f0000000000000e0e0000000000000e0e0000000000f000000000000000f000000000000000c000000000000000c00000000303000000000000030300000000000002020000000000000202f0f00000f0f000000000000000000000f0f00000f0f00000f0f00000000f0f00000f0f00000f0f00000f0f00000505000005050000050500000000f0f0000000000000f0f0000000000000f0f0000000000000c0c00000000f0f00000f0f00000f0f00000e0e00000f0f00000f0f00000f0f00000e0ec0c00000c0c00000c0c00000c0c00000c0f00000c0c00000c0f00000c0c00f0000000f0000000f000000000000000f0000000f0000000f00000000a0a00000f0f00000a0a00000f0f0000080800000c0c0000080800000c0cf0f0000000000000f0f0000000000000c0c0000000000000c0c00000000
|1,6=>0x80800000c0c0000080800000c0c0000080800000c0c0000080800000c0ce0e00000a0a00000e0e00000a0a00000e0e00000a0a00000e0e00000a0a0000000000000000f0f00000000000000000000000000000f0f00000000f0e00000f0e00000f0e00000f0e00000f0e00000f0e00000f0e00000f0e00000000000000000000000000000000f0000000f0000000f0000000f0030000000f000000030000000f000000030000000f000000030000000f00f0000000f000000000000000f0000000f0000000f000000000000000f00f0f0000000000000f0f000000000000030300000000000003030000000000f0000000f0000000f0000000f0000000f0000000f0000000000000000f0f0000030300000f0f0000030300000f0f0000020200000f0f0000020250500000000000005050000000000000d0d00000c0c00000d0d00000c0cf0f00000c0c00000f0f00000c0c00000f0f00000c0000000f0f00000c0000000000000000003030000030300000000000000000000020200000202f0f00000f0f00000f0f00000f0f0000000f0000000f0000000a0000000af0f00000f0f00000f0f00000f0f00000000000004040000000000000404f0f0000000000000f0f0000000000000f0c0000000000000f0c00000000
|1,7=>0x505000000000000050500000000000004040000000000000404f0000000f0000000f0000000f0000000f0000000f000000000000000f00f0f00000f0f00000f0f00000f0f00000f0f00000a0a00000f0f00000a0af0f0000000000000f0f0000000000000f0f000000000000000000000000c0c0000000000000c0c0000000000000c0c0000000c00000c0c0000000c005000000050000000500000005000000040000000400000004000000040000000000000000f0f00000f0f000000000000000000000c0c00000c0c00f000000000000000f000000000000000f000000000000000f00000000f0000000f0000000a0000000a0000000f0000000f0000000a0000000a00f0c00000f0000000f0c00000f0000000f0c00000f0000000f0c00000f000000000000000000000000000000000000000000c0c0000000000000c0cf0a00000f0a00000f0a00000f0a00000f0a00000f0a00000f0a00000f0a30300000f0f0000030300000f0f00000000000000000000000000000000f0f0000000c00000f0f0000000c00000f0f0000000c00000f0f0000000ca0200000a0200000a0200000a0200000a0200000a0200000a0200000a02f0f00000f0f00000f0000000f0000000f0f00000f0f00000f0000000f00
|1,8=>0xf0000000f0000000f0000000f0000000c0000000c0000000c0000000cb0000000b0000000b0000000b0000000b0000000b0000000b0000000b0050500000505000005050000050500000404000004040000040400000404f0000000f0400000f0000000f0400000f0000000f0400000f0000000f0400000000404000000000000040400000000000004040000000000000404f0f00000f0f000005050000050500000f0f00000f0f0000050500000000f0f00000f0f000000000000000000000f0f00000f0f00000e0e00000e0ef0f00000f0f00000f0f00000f0f00000f0f00000f0f000005050000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000f0000000f0000000f00000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000a0af0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f00
|_,_=>0
def sP:Nat→Nat
|0=>0x10ac2a010182804061504c0c1f008a40613048a036010c854042703008020313018040a078940c0a0b8202a01010181e24010041e061181814090405414010c888420a0986412200304c3c1f0e8183c150107414010b054380209848361a0085832150581814180b85414010b0542806098482210030081e0e0680c04010602c0c0a048200e010300c0a04018080200
|1=>0x300814030090014021a80c2a3f0500c0202098f8260300818143d03004200f0a88402020b054143c0302876090a818140f0085474060982806390b818020a0185470060987806020e8282603030dc6c0a010d4063419818040f0a804640a030082a010c004140601808620a0085806151801826100f8045e0a008642a0217008020f0a8185a060103c2a01160280206
|2=>0x19480c1305144241f030041e50010840c130f00c044f010281e1500904140103054044e0504c2c1f09134260103028064c030081e150092c0c030a808024a010040c490785414130b00c0248030083c030991c0c030a80802460302806010101c06020300414450300404030a81014060a80802440304c060a008e814010b0642a430102806421990414020c8540241
|3=>0x101806012f80802350d83c2a060100c14012f0040615030084e01098583e0f0d828260201804ba0605008025c0a82804060a804b606010281e5a2c818040a0196066060100406152b808020a018184601010582a0f0d818260a0f8043a0a0081832022b018260a0480caa0a030582a010c00404190a828a80601004065328018040a018940c0a0a804041d0084c041b
|4=>0x40180401259b42a0a09858066c1b004040601854d61303028d41f0900c260604828500a0080832131100c260a34818d00a09808320110018041505004ce0309858121e0d84c040601828cc06098041e1f31018040a0f1942a01010180615320280215010b89c0601028060131818260a0185caa06010282a0123818020f0a808c40a098180609308280c0301180660a
|5=>0xa80812020082806063d0180202019e4a0060982876091c84c04030506cf00a0985832120482826063b8242406010041e150682802060c808ec130100436033a828260909018e8060982876090c018040a018cc4a0609828061704018040a01804e606010781e1519818020f0a808e4060100414710a818020a01854e002008181e153782802190a808dc06098280609
|6=>0x304c021f4504c040601829120605054020244018060200964160a0081804034380c26010d8090c06018540401428280c020a805080101018140341818260a0480c22060980d0401408180401052002a060080806153f8280602108041801018540c023f028060600808fa0609828240208818260a3e0243e06010281e4219818040a018346601010642a0a3d8183c0f
|7=>0xf03c2a980304c143b0482014010100c2a97098080c03008a40c0a048ec0e060503c02154b01804014a80ca00a008540c024a04c04060082926130082806024900c040600829220a0080806151700404060182920060523c04180a808260a090651c0609828123b030041403098e014130100c028d030041e15011a4040a0f00c2a0c030081e01460540c0a010042a8b
|8=>0xf808021b07855460a0080832155100404060184cd60a01854020250818040a0700c1a060505c0615010281e15008300c010500940150980c040a0327c04010500c0c9e09808140601a740c020082938150080c26060109c040105054328e098080c010526c14190a808029a0104c14120306806130086c04280304c020a01a5802020c8541499030083c0f0a8380c02
|9=>0x80c966d008080c190a828a006010281e150090806060987804093501804010500c2a0d0184c0c1b00808d4060982806180b81814090b80c2a0609804f8100f82826060f8495a060982824090f80c0c0a0100558060f03c2a025582826022680c4006010280203550280c15010055206052a012180a808021e0a8194e06098280609530180202078554a0a098194812
|10=>0x529c2a06098283c090187c26020081814035c01802030a82804b703008020a0980ce203098041406012d80401030296a06098283c02018600c130500d6802048180203052cc0421030280203198096406050780615010240602008283c065882802020300c2ab003008260a018055e06098283c120107c1413030d83e010900c1401030095c060500802180a8180413
|11=>0x30280615008098a0601004140309b1014010101934030a80c26020501802c30184c021e0d8082c060100c020a2001814020080c26c2050080c190a804b213050040cc101b0014130181804015f818260a0f00806be01004061505019320a098180601012f40c130500c24023482826060b00c02bc0304c141e0180976060500802030aae814020081806155c8080206
|12=>0x98080c030533c0c0a0180404ce0104c141e01818d8060500802030380c26020081814cd0184c0406008285002098041403033300613008280c0265818260300848143a010040c0a01a9d94130300c040a00b2402060185404040504c0c19090081203098080c01053200c0a01004061563808020a018540c8e0184c2c010482836060504c0203013180c1300828063a
|13=>0x500db80a008080c030a9d80c020182802136d8280c130136806120304c060a00809b2020980c0206053601402030642a011981814030a80404d705004061501019ac06010281e15009640c0101028d4030a81814030080826d50500404d4018540c130507806021c818040a07805a6150504c060601005a40a00809a2030a81814020080c26d00504c02064d00c3e01
|14=>0xc80814130080c820a098080c0300b98260200818060a7282826010300c04e40304c3c0307808120a098040cdf0187c0c1300828067c4b018260a019f0040903008061505005c60a0300c2a0200b88020205019c2030a818040305005c01301028361900848260600828d4030f82802060137c06150504c060600809bc0a008082c03098d00c130102806016e8180401
|15=>0x500c2a023481802020803c2a060982804090c0480c020184c14011902802130100c0c6e05004040601855440a008080cea018540c130092c06020f81826020500406e9050040c165900c2a020500c2a01033a014130100c32015680814030084826410302826010100dce030100414065884c020a03384061f03008140f0a8046606098041403012580413008783603
|16=>0x304c14170504c04063b804240a0080c2a06013cc26060180802f2030280601013c414130305806017800c020203028a8ef0504c040601805dc010300c2a020501014060c85404010481826010803c3e060980802030520004010503c2a065180826010183c0c8e0504c020201819da130080c1402033b00c02008280615758282602031d0021203008020a019780c01
|17=>0x53f40c0201829f801070182601051f0041f0504c0c037d8046c060100c2a01053e80c020523c06151980c1413010055ac1050040c160980df20a098180677008240c1301804048a0980404037c018360a0300802da018540c130102806017b84c0c030102802f60504c04160c80424060987806f5010400c020082806137a0280c130100406840504c020901818e803
|18=>0x8382802030c80826d10504c0416018060c060500802030a81c0c130082806020882802060b00c2705010040c0a01b281413008180403820080c0a0180425030500406150300a04060104c060f00a3004010306c06155982804010300c2b01008080c15050f01401018082606800280c030a80802ff03008060a0084dfc0101028201503064040a01854020c030080601
|19=>0x523c040901854140200c34061503008060a07806180a010040c030ac2c0c130523c24020f81814a80480c2a0609804140201c2804010302806b50304c1401178083e06098081203052300c020507930030a84c140103304061f0504c02060100e1203098046a1b014200c130182904015582826020300c2c78030280401048602a0609804060f011a4021301018060a
|20=>0x100e30060100414030a94c14130081a2e0360018260a47824061f0304c15080f80424130080a101b018640c0a0983806028781804130f00e2c0a0980c040103454040a0184c2a0120804260a0300c05140304c020a0180a2601098080619054480c0a0100406138880814130080c66410304c06010500a20060504d30030143c0c130523c04030c01826030080a1c06
|21=>0x9081826030503c0296018280c0200c823e0a030580615008d80c0a0180466028f00802060d83c2a03098081401034740c020526006590304c060a0080a38030304c021e011a814130081806028d8282603030640478098280601010191a03098080c0105468140103009f21503008021e01854a00309804140203464061301058020a47018260a010047218030282601
|22=>0x184c020a9502804060a864030601828260200b46520a0080c2a02030b804010302806159400826010500c0d27030083c030784c1c0a00818072610818260a04848041f030083c030784d300a008082c19098541401018080c139280426030101815240504c0606008086e060982802021d81802020500c2b23098080606050064406098291e02018e42606008081403
|23=>0xf818040a07804f8150300415080185442060082a64030107c0c02050780613198040c030a80842040100406150501a620a0980c0401034c014010981806029780826010f00c0d2e0504c0c028b80c240601004141301a701401010642a340104c020a4700c320a0980c320200a68260a0180404069680814030a804660c0982806010101a58060500c2a01014ac0c02
|24=>0x980c14013e004260203028073a0084c0c1b0180a720a008182c030a90c14130101802039c018261e0184804100304c140309009e00605008023b0380c0c13050242e0a008080c0309cdc14060080806159b018260a01bd404620304c020a0100d40060100c141300cd414010185404069a00c2606050080333050040c190a8096403098082006009240c0a09804ca02
|25=>0x5980a3c06098287609098280601012340413018280206a101814130080c05410304c020a0180a800a098080ca4018480c020185414015780c0c0a0100413030084c04039f82836060104c140f00cf80c13050083001090282603034f402090304c060a0080a780605008031f018540c020082806130682826020300c2d3b03008140f0a80530130080814e1018640c02
|26=>0x500802030ab180202030582a0a0781814130080c04c50504c02068b80c3e060980814f8008480c0a010040613a281826010500cf83a0504c040601806880a03008061500c8002130506c0602a1808260a018480c2d050040c0321c7802130300c3e0a2a01814020080c26ba050040c028b80c2a060982802be0107c0c010142006152800426020300c145203004060a
|27=>0x1854054b0504c041601804d806098043c100187c0401030d42a0a078280c030a808034a03008020a019600c0a01004061568018260101ad004100302806010980a9201098182c1f0503c0413008280606a402802030a8085c060100c140186018021e0185404100304c14100f804240609808140300d1c0213050180602a3018260a5400c12180104c021e018194e06
|28=>0xa900c2a020987806120306c0c13010280601a8818260a0480ea0010980806fb0506c04010500c2a061681826030084814960304c14030900812060980414034b004260303028054f030080615050069c03098182c090507814020300548030a818261e0183c04ab0304c14a801824720609828054d0184814060184c040171028020303008261403004054c018541401
|29=>0x980c1401015601413009340602ab818260a01848046203028020e0180a3c13010d4141b0184814010105832150084c04060500eac0a098049a030150c0c0a0100430130a82826010300c055503004141001854420609804067c010400c020500406151980c26020300415540504c04065680c240a0300c2a0200d4c14060c85404011b01804010500c26eb050040406
|30=>0x80ec2020087806150306c14130081aba030f82802060c85404430184c020a348182c060500c2a01015800c0a01004075f03004060a28008420a030080615008241406008080615af02802060157406150304c060a0080ab80601004144b01854260200818060a3a82826060156c240609804140201d681406098080601ac80c26010145c141b008080c150c8294e06
|31=>0x80acc0a030d956030a81814020080d8e0309808140600a180c0a0100476150304c040a01806ca0a0080c0c02099381402018540c011f8181403008cc04210302806150080ac8060100c140f00b80260200818060ab181804010500c2653030280401018562206098280203010e404011a82836030a818260a018ec1202008181403b102804060185402ad0304c040a
|32=>0x10040c0960818040a00a60061501804260203028a8030304c141e012ac1413010186a030900802060506c061501818260200829020a00808060609d9c02130100c0c0a1e01826010182804820181814020084e3e060104c141e01bd4260101028200303064020201818320a65018040a0f00c2a330302804010980cb8020081814030a9bc0c1305024241f0304c060a
|33=>0x9828a00601004141e01dac0606098043c020800c0c0a01006d40601004060a0784d6606098081508018042403050040406b4804260601808153903008020a0f00c26150504c04062680c240609808141001805ea060104c020a01cf80c130500c02025e80c14060980803200182826010300a2e06098280601015a00c130500802030486014010300964030a80c260a
|34=>0x8280c2d050040c030104e0a060982804ab018480c0a0100550030a80c1413035b4020901818260a0f00404090181804130092c1402008186a030a80c14130101802a403008140309804b20a0084c0c160187c04130081836030781804130182802d30184c0c010153014010304c04037c828020203058061501818040105078276c0304c14020080c1239030080203
|35=>0x501802021b00c2a060100c140f0084d300a008080d700185414010104c0c035182802030306404135900c0c0200828276c0181826010507804620300826030503c027c030081403008482633030082603050062c06010282601018cc0c13008291e030107c0606098081401b782826020181832018302804010313406150182802020304ea403098180202b700c0413
|36=>0x828061e3e02802060185404430980802061a80c140f0181814130080ae401098080c16018281e030980802350506c0c1301028200300848060605008020909c80060a098080c015680c0413008780c1b01818041300dc4060605008020909c7c0c130500812030084806060982804010480c141300818055d0180802060540c06060104c020a2580c2602008181449
|37=>0x8283c0647018260a01006e60a0980c0c19010046c0a0084c06060c80a7a0a0084c0602031d006060100415320504c04060c804240a098040c3501809800a09818060200c3c14010100c26150328c060a098186cab0304c14020480dea060104c020a01ad0060a03009640107018260a0100476030504c0c160082414010300c2a028f018040a0184c2a01198180413
|38=>0x18540242030082603050045e060504c0298018083e0a0304c04b201804240a09808024d018640413030283603008480c130500c0202a8008260a01804240683004260201818320a538180413055d0060109028260200818070603008260300848147c0184c04060b004141e0300826010500cf80605008020901dac1401098082c030c81814020082406130a80c0413
|39=>0x518282606018083e01ba82826060180803750184c040a8401802350300814030a804660601004148f01854060609804140234818260a010240612030082603008291803050040c1609ac80c130500802031d82802130305806020f82826020305806010902802020306426150184c0c0101028d40601004061505140061305008020604ab40c02098291e0309018040a
|40=>0x9341413018183202008241401010183215018080206055dc0c130500c0212010e40c130500802031c81826010102806f80104c02060500d4e030304c14a804818260a0100406be01818040a0f04d300309818141b010041206098280401018600c0a0100412030a818260a00848041f0504c0c021b00c02120184c020626828050801818140200dd814010100c2a06
|41=>0x300826010500c141303004043603008260a01805ea0a0084c04030306406060982804015400c1401098080c1601828020609809640303008141300a600602098040c0a0d81804010500c2a03030080213055d0060609804040a0800c0c1305008020903008020a01dac0c020082806130a80c0c0209804148f0181826010102a10060104c1403008480613010282006
|42=>0xc0c02098041403
|_=>0
def sO:Nat→Nat→Nat
|3,0=>4
|4,0=>0x1c940daa0685031a817940b2a0545027a8129408aa040501da80d94062a02c5013a8089403aa0185009a80394012a0045
|5,0=>0xf7b07a583c6c1dd60ebb07458396c1c560dfb06e58366c1ad60d3b06858336c19560c7b06294308c17e60bc305c982d8c16660b03056982a8c14e60a4305098278c1366098304a98248c11e608c304498218c1066080303e981e8c0ee60743038981b8c0d75068b032d818ac0bf605cb02cd815ac0a76050b026d812ac08f6044b020d80fac0776
|5,1=>0x1b7b0da586c6c35d61abb0d458696c345619fb0ce58666c32d6193b0c858636c3156187b0c258606c2fd617bb0bc585d6c2e5616fb0b6585a6c2cd6163b0b058576c2b56157b0aa58546c29d614bb0a458516c285613fb09e584e6c26d6133b098584b6c2556127b09258486c23d611bb08c58456c225610fb08658426c20d6103b080583f6c1f56
|5,2=>0x269b1335898ec4c1625db12d5895ec4a96251b1275892ec4916245b121588fec4796239b11b588cec461622e2915988a0c44a6222310f98870c4326216310998840c41a620a310398810c40261fe30fd987e0c3ea61f2a8f7d87b2c3d361e6b0f1d8782c3bb61dab0ebd8752c3a451cf30e618724c38c61c330e0186f6a3756
|6,0=>0x34439a05ccf4e6746336b999d8cc0e65973293992dcc88e63d731b398c18c52e622730db9851cc1ae6067300317e5cbe4e5eb72f239775cbaec5d072e4b9709cb76e5b472d6b9699cb3ee59872c8b9629cb06e57d62bb395bdcad0e56172ad395554a9ce54772a0394e5ca64e52b729239475ca2ce50f7284b140d89f8e4f572773939dc9c0e4d97
|6,1=>0x41fba0e59064e82b74123a075d02ce80f74043a0098ff6e7f563f739f9dcfc0e7d973e939f2dcf88e7bd73db39ebdcf50e7a173cdb1e51cf1ae78673bfb9de58ee4e76b73b239d75ceace74f73a439d05ce74e7337396b1c99ce3ee7187388b9c29ce06e6fd637b39bbdcdd0e6e1736d39b4dcd98e6c5735f39addcd60e6aa6351b9a71cd2ae68f6
|6,2=>0x4fa327b5d3cce9df74ecb2749d398c9c574df3a6ddd360e9a974d13a66dd328e98d74c33a5fdd2f0e97174b53a58dd2b8e95664a7ba521d282e93a7499ba4b1d24cc91f748c3a445d214e904647f323ddd1e0e8e974713a36dd1a8e8cd74633a3019172e8b27455ba291d13ae8967447ba221d102e87c543aba1b9d0d0c862642dba151d09ae8467
|6,3=>0x5d632e95d73ceb9775c83ae25d704eb7b75ba3adb5d6cceb5f75ac3ad45d696cb44759ebacd9d65eeb287590bac6d9628eb0d75833abfdd5f0eaf175753ab8dd5bacad6756832b25d584eabb755a3aab5d54ceaa0654cbaa49d516ea84753eba9d9d4deea687530ba969d4a6ea4d65233a8fdd470ea3175153a88dd438ea1575073a81dd402c9fa7
|6,4=>0x6b2bb579daaeed5076a4bb509da76ed3476973349dda40ed1976893b42dda08ecfd767c2b3c999d6ece4766ebb359d99eecc87660bb2e9d966ecac7652bb279d92eec907644bb209d8f6ec747636bb199d8beec587628bb12d988acc3e761bbb0c1d852ec22760dbb051d81aec0675ffbafe1d7e2ebea75f1baf71d7aaebce75e3baf01d772ebb27
|6,5=>0x78eb3c59de1eef087780bbbe9dde6eeec7772bbb79ddb0ced177653bb0ddd78eeb577573ba9ddd40ee9977493ba2ddd08ee7d773b3b9bddcd2ce62772dbb951dc9aee4767203b8e5dc64ee2b77123b875dc2cee0f77043b8099bf8cdf576f73b79ddbc0edda66e9bb731db8aedbe76dbbb6c59b56cda476cebb659db1eed8876c0bb5e9dae6ed6c7
|6,6=>0x203ef0187808bc029e008cffd77fbb3fc59fd4efe467eebbf59df9eefc877e0bbee9df66efac77d2bbe79df2eef9167c5b3e11defaef7677b7bbda1dec2ef5a77aa33d35de8cef3f779c3bcc5de54ef237
|7,0=>0x8f53c78de3b711d478e644712237911b578d73c69a233ef19788c83c625e306d17c78babc5b9e2cef16078ac44549a296f144789ebc4d9e25ef12878913446de228f10c8882443f5e1ecf0ef7874b438621b310d368663c312217af0b588573c29de140f09978493c22a2106f07b883a3c1b5e0ccf05f782c3c145e094f043781e3c0d5e05cf0268
|7,1=>0x9df3cedde75f13a789d03ce65e724f38a89c1bcdf1e6eaf36d89b2c4d79e6ad134f79a3c4cfe266f1330799444c822632f3127985bcc0e25f712f56976c4b9625bcf2d86968bcb262584f2ba895a34ab5e54cf29f794cb4a49e516f283893dc49d1e4d91265792ec4959e49d1246891fbc8e1e464d22a89114486de428f20e6903bc801e3f2f1f18
|7,2=>0x51fa28ed14706a353518a28b6f4547a26bd11da880f4397a18c50a9e846f41c7a0a45032280cd3ff79fbc4fc1e7d113e179ed3cf4de798f3c57
|8,0=>0x29f6d4f47a76bd399e9bef4d87a68bd329e986f4bd6a5b3d2bde950f4a26a4dbd251e91af4867
|9,0=>0x15016
|_,_=>0
def wAt:=mkWire dB 396 236 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 9 17
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 10 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x18290180901019009610aa3f0184d0082b03029018290184d01019078240080901809018290185d04aa301005010040b0290184d01819010191990b0a8050a8040184d07824008090184d01829018090180500c210102b0a8090a82b0184d01829008190180501809010190a80a0184d01819010190a8090184d01829010290184d0100501aa1010040f01b0184d0182900829108280a8090184d0181901019
|1=>0x180900809008290f878018090180500829018090100501879008291d8250100501aa1010040a8780184d01829008291990b0a8050a8040184d0185e04aa301005010040a8050184d01829008290a86f0184d01829030291d8260100501aa10100409058018050181901019030290082901005010190f0090180901829008290185d04aa301005010040f0090184d01829008290184d01829050190081b03029
|2=>0x102901879008290085901805018090101901809012ad018050100609058018050300501019078190184d01829008291caa30182501005010040a8190184d01829030290184d04aa30100501004198180a8050184d018290c8780181901805008290084d0184d01829008291d8260100501aa1010041d84d0100501aa1010040f01901819018050082901d41090080180501005198180a8050184d008290f878
|3=>0x184d0081b0184d0186d0302901db20f04d0082901ddd0d84c03029018260080900829010050187a008290a8090a8290184d0104d0183909805008090184d008294704f0f019008290adb70184d0101b01805018090080a09d752680a008190184d01826010050192d05261098060a82b0184d018190a8040184d018290502600809008290a8780184d008290502600809050190184d04aa3010050100401809
|4=>0xb0780082901019010b50f01b008293e00809029018055384f0186d030291082b0a8090184d0aaa30184d010040f0190184d008290302901005010191980901839098053e00801879008290a87b0184d0082903009050190082909e250902b018050a8070184d018190c824010050181901aad0080b008295981b0a8290184d0f00b01805008290900a01805010190900b01805008290a8240184d010050a8d7
|5=>0x5019018090502600809011b30c807018190a81b0184d0101901e2909a3f0082b0adb50184d0101b0180500de10980a0a8050184d01819011670a8070184d0a8070184d018290184d050260080909aed0900b018050184d035e30980a0900901805008290184d07806018290c8db01007018190184d035e10980a01809030d90080aa804e09008018050c807018190082901dd909aa101004053050302601005
|6=>0x184d00829018050f81b0180901cc909a3d0082b0184d0182901029018050182601005009410a82b0184d1081b01ac9098090184d0b04d010190180905261098060184d0104d010190b00501819010191981b0904d0180501dc9012610980601809034210102b0a8050184d018290181905019008291981b018390980501809010d70081b3e00b018790082901005018790082909b4d07806018290180501819
|7=>0xa8050184d0082b5681b0b0050101901de10104f01019a802909008018050302901c210102b01029018060082901c82590050980904aa301005010040180501db50101b010d10a81b0184d0556f0f80401809a804d090080180500b010180a010192a04f0b02901019095b7018050101b1082b0a8090184d010050184d018190180901829010290a8190184d018290f0190182900829032090780b018290a879
|8=>0x10190184d01826010050f00b0182900829054fd0185a01019035e10104f018190aaa10184d010040f87801809008290f84f01809010195384f0186d030290d84f01805030290534d07806018290a8290184d030290a8d50184d0081b0c82b0184d01819098bd0780701829018190184d01029198180a8050184d09e270902b018050084d0784f018290180901879008290080a01859010191982b0a8050184d
|9=>0x184d008290f05a01019008290513503005010191c80f018250100501805018090102b01819030290102b0f80701809098050780401829008290343d0f807018091981b0a8050184d0b02b01819010190a8270184d010051981b0183909805a802a09008018050184d032a10100409b4f07806018290184d010050100401ddd0d84c03029018090780701829053d501806010050184d0084f008297d80401859
|10=>0x310d0a80a0184d0a86d0184d030290c87a01819008290084d01829008290a8090a8080184d0180901805010050184d0181901019051d10f81b0180901d4109008018050a8410184d01029008f10c82b018193e00b07805018299004f5900509809010070184d010190184d01829030290a8070184d098063102b0f009008290f93701809008197d8040c80901819051a10b007010190184d01de10980a0a82b
|11=>0x1004034790a80b0184d0d82601005030290104d0184d01819050d503006010290180901a61098060184d07805018290a8090184d0102b0180909a3d0082b0904d01805008291082b0a8090184d031410a82b0184d0781b018290082901805010d50081b01a550f04f008290a81b0184d01819018190f01900829030d90100701819198180a8050184d051650a8070184d0c8050184d0181900b45035e10980a
|12=>0x1aad010060785801829010190100501aa1010040354109008018050180500db50101b598070a8290184d0d84f0100503029050190185a0101901b4d07806018290180501826010050184d0484f010050a8780184d008297d80701859010190084f0184d0182901819034210102b019520b029010190f82b01809050190a80a0184d0101905009018050082900af10900a018051d84d01aa10100404aa301005
|13=>0x10290187a008290182901809010193e01901879008290310d0a80a0184d09b4f0780601829050090184d00829018050180901029be80601841010290f86f0180905019018260100501004078190182900829018290184d0101901809010d50081b0180501c210102b590050184d098090c80b01819050190f01b01805008290a80b0a80a0184d0b02901809010190a8240184d010050184d010d50081b01809
|14=>0x1019010070184d018193e04d01879008290184d0b04f010190501901805008290900801805010050501901859010190f01b0184d008293e00b0902901805012ad01805010063e00b0187900829009430a82b0184d0082901005010190184d00db50101b0080b01829008290182501005010040cde30104f018190184d052a3008080310f0a80a0184d0c8070181901019018290184d0081b0aa3f0184d0082b
|15=>0x800601029050190184d008290a80a0184d01819030090f00b0082901da909aa3010040a8090a82b0184d008d90184d0080a0a8d90184d0080a0184d0526109806018050f80401809019a50f00b0082903029010d50081b0c8290184d01819033010180a008190f00901805008290184d01819010190184d01826010050a8090184d010290102901879008290aa610184d09806568290b00501019018050b005
|16=>0xc84f018190c82b018190780b018290484f01005018060082901819010295384f0c829018190a8050184d0082901c7d0484f010050a86f0184d030290180901805010050184d010060080a0aaa30184d010040184d01aa101004008d10a81b0184d011090a8040184d09b4d07806018290a87a0184d008290a8270184d010050184d050190081b0100501aa10100401c0d0d84f030290b0050184d0101901e1d
|17=>0x1829030290780601829052a30080801de10980a0184d010190f04d0082901825010050a82b0184d0184e00829050090082909aa3010040784d01829018050102b09db70101b0f82b018090184d008290180500819018060102901a3d0082b013d5018065900509809010d50081b013d70180601826010050184d0980903026010050184d098060b029010190080b00829018050081b0184d03029052ad01006
|18=>0x2680a008190d84f030290526109806050d50081b0184d0080a0084f018290184d0981901dc1098190104d018190f04d008290f0090082907805018290904d0180507804018290183909805018090082b00c230102b0c805018190184d008190b04f01019052a1008080f01b008290f84f0180901805010060184d01004008090101b008090082905261098060184d0081b00db50101b0a8070184d0180901019
|19=>0x10050f0190082901aa30100401007018190c80a018190f81b0180909a3d0082b01805018190180a0081b0f807018090a8190184d010060080a01806010050187a00829098050980901aa10100401005010190a80b0184d0a8050184d01879008290a80a0184d018290081b01261098060182901019050190081b01805010290484d010050b00501019050190082905263098060484f01005018050100501005
|20=>0x1809030060102b0a8050184d0184d0082b0f00b008290180501005053d5018060104d0101901aa101004018090101901805010190184d0181905026008090a82b0184d0302501005018050082b0a8040184d07807018290180909806018050980901819008190180503029090080180509019018050c82901819018050982901935008190902901805008290101901879008290184e0100501819010190184d
|21=>0x80a018060181901004010190980909806030290184d0982901029010050184e0184d0082b0102b01805030050102901005018190184d018190d84c030290900901805018250100501c210102b0186d03029010050100401aad010060084f00829010050302901826010050184d010050180901805018050080a0500a0081909aa1010040a8190184d0f806018090f806
|_=>0
def oO:Nat→Nat→Nat
|4,0=>0x140028005000a00140028005000a00140028005000a001400280050000a00000000000000000000000000
|5,0=>0x82010401ea03d007a00f401e8039407200e401aa031406200b5016802940520095010a021003a806500c80190032005500a8015002a005400a8015002a005400a8015002a0054008a011002200440088011002200350068009401200240048009001200240048009001200240048009000a801400280050
|5,1=>0x1020204040808101020204040807d40fa01f403e807d00fa01f403ca07540ea01d403a807500ea01d4038a07100e201c4036a06d00da01b4036806940ca8194030a06100c2018402ea05d00b2816402c805900b2016402c805900aa8154028a051009a8134026804d009a01250248045408a011402280414
|5,2=>0x18a030505ea0b9416a82d405a80b1416202c405880ad415282a405480a5414a029405280a50142827504e809d013a027404e809d013a027404e80994132026404c8095412a02450488091011a8234046808d011a0234046808d011a0234044a085410a021404280814102020404080810
|6,0=>0x29e0530ca60149328c650cca0193d327a04e8c9b9934326804c4c988131025c64acc9419253244648808f991f023e0470c8c9919022c64580899910321a6434085190732086404c7f18fb31f603ec07d80f831f003d4c7918ef31d863a4c7318e331c0638007000dd31b4635cc6a18d1319c632cc6418c53
|6,1=>0x39a6728ce501c7338867100e099be337666e0cdc01b5336466bccd619ac03526698cd301a333460680cce999a3334065ccca199403226638cc7018e031c06380c59988330a66140c28185030465fccbe197c02f265d8cbb017332e065c00b6996d02da05a8cb3996702c86584caf195b32b06554ca9194f3
|6,2=>0x4a86944d288251049c69381259a48348a6908d2102420484090811f9a3c347268d8d199a33046068b4d151a27344e0890d120221343c686cd0c1a1804300854d091a0f34186824d031a03340067f4cfd19f733ee07d0cf899f103e207c40f881ee33dc07accf581e833ca6788cef99dc33b26758ce999d03
|6,3=>0x5a46b3cd661acc05926b2416482c635866b00d5e9aba356e6ad0d589aae355c0aacd5582a835500a94d511a9f353e0a7c14e1a99352c6a581499a9305206a401469a8a350e6a1c1421a8134fc69ecd3c1a7534ea09d413a827504e469bcd361a6934cc698cd31826304c06974d2d1a5a04b4096812b9a570
|6,4=>0x6b26d58dab035606ac0d4cda81b4d36946d1cda21b41367c6cf819d9b3b06706cd4d9a8335066a0cc8d979b2c36526c98d919b2306460c80d8e9b1a362e6c50d8a0311361c6c2cd858308360a6c08d7f9aff05fe0bfc17f82ff05f86be4d7b1af335e06bb4d751ae735c86b84d6f1ade05bc0b6cd6c1ad53
|6,5=>0x7c66f80df003dd37b46f681eb9bd437a80f501e89bd107a20f38de703cb37906f14de11bbf377e0ef0ddc9bb637666ecc1d81bad37546e9cdd21ba137420e78dcd9b98372a6e48dc90392071e6e30dc49b86370c0e0cdc1838037000df4dbe837a36ee6dd0db89b6e36d66da0db29b6236be6d7c1ae1b5c0
|6,6=>0x2189c2e385670a0e129c250844707ce0f841c3838107020c9c19082c704ce098410381a70342051c0738087004dff1bfb37f60fe0dfa9bf507e46fbcdf61be937d20fa41f31be60
|7,0=>0x96452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b14342
|7,1=>0xa6254bca96952b2a52549ca9295232a42547ca8e951b2a32545ca8a95132a22543ca86950b2a12541ca8295032a0253fca7e94fb29f253dca7a94f329e253bca7694eb29d2539ca7294e329c2537ca6e94db29b2535ca6a94d329a2533ca6694cb2992531ca6294c32982530065f14bc297452e0a5b14b42
|7,2=>0x159cab295632ac2557caae955b2ab2555caaa95532aa2553caa6954b2a92551caa295432a8254fca9e953b2a7254dca9a95332
|8,0=>0x2bd05791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691
|9,0=>0x57a0
|_,_=>0
def PO:=mkPO wAt oP oO 20 9 511 15
def pmP:Nat→Nat
|0=>0x20400080000128000410000fc0003a0000cc000310000bc0002d0000ac000290000880002100008000019000054000120000440001000003c0000c00002800009000020000060000140000400000c0000200000400000
|1=>0x8a40022000085c0020b0008240020800081400201000800001bf0006b40012000047c00119000460001080004140010400040800101000400000af0002a4000a200027c0009a00024c0009000023c0008d00020c00082
|2=>0x1abc005040012fc004af00128000489001208004800010fc0040d0010240040800101000401001000003bf000ee80039f000e3c00381000c4400308000c00002bf000ad4002b4000abc00295000a2800285000a000023f
|3=>0x1083c041af01033c040af0102840408201007c0400e010020040030100040261f008efc0239f008e3c022840084c00211f008400020b100823c0202100807c0201000602c0142300423c0101100403c0100000201400801
|4=>0x1000844000808807c2201308407c200820600001480d04083c102090400000a0b10280c40a01102803c0a00102428409083021abc084bf0212ac0833f020464080a1020200080310200040621101411c0442f01087c04211
|5=>0x2802f8a008f2314bc8c425231014890a322423c884af22028c8452f20428c8039f200a7c8028020040080080200030800032000005820f160084580091412bc40c0c101afc406be101abc4062f1008e04021810083c401af
|6=>0x680e7da018f680479851cf61423d841cf60463d8108f600a3d8008b6002298000a6000092029f444a3d1100e4440251100844082d1000b404a3d008024010a90028f400209000084000150000440000900001400000c028f
|7=>0xe0147f8050fc1143f0031fb0343e807bfa014fe8053ea014be8050fa0063e8018aa000024023e90087e401af84083e0451f80943e0220f8022ba0023f8008a600219800826001bf8006be0012580000a00000700ab9c008a
|8=>0xe1143f80d0f
|_=>0
def pmB:Nat→Nat→Nat
|4,0=>0x10000000000000000
|5,0=>0x37000000000000000237000000000000000200000000e00000000058008000e0000001820000800000000000000000801a8000080000000000400010000000c6000018c000000000510000182380000400070007c02000081c0000000780000000000000000000000000000400000000000000e8000f000000000000000000000000000010000000
|5,1=>0x46e0106800001e0000000ad0080000c60000000002101c000000000000000000000100000005300004000038000000000000000000000066d000000007000000000
|6,0=>0x103a0001d0180182070f1680096092b4040001804002d00004020400004a8000f00400000000002371b800000000b1c0200570ac0035158001a0000164ea003b8055a3d03a5418390000400050393004410000802c4000bc000002809aaf31d8000200002c802003d0003e073000002020381426d0000000001003d00e371d2c474070700000181581002780381c0e02
|6,1=>0x3b07c02002c00000044394402c10394c960d000180002001bdc40200000025e0100198003d8013cad008015a840200964900000000000630c089f01014000004814040000000020023804000022001ea371b81c000000000040100b0402001739c040100004001265144ce000001c12232b1446e1e2a9613402000c8040000000001100004004d120b0020101028042c
|6,2=>0x44004000767000480100000c60000010004a1b96d5a0100081e605698001a07010041a01000041201088040000008887a62000240029000dc0007568e428371bb898201580001200009a00000000040e0140020020109000700038a240000000040e1e038490a000000410020380400c1718080037069189c00000000000012b45a3e1a2646201578c03800000780201
|6,3=>0x1845400b15260023908004600000a400160040051008018c7261004a2c7000080400210e81a49000000200
|7,0=>0x6e9cd38216dba8fe9a459f12ee417ad5ac8a4733cc2b95510d58f94d8bdc03612990d65f5d064d283281b142f8282fcf2bc552042ae61e324765e5f385ca2e4306d68c87829080166d3705efb512ad765f5eba46c8f15378a0c076a50904f51a802e4e5b2759a5f1b1d04ea8483f5eef22426020b3761596e3f46975ec5728061dc283f3494c666429db2cb77be5523c
|7,1=>0x10c42657aa49226e6893918eb6a86c369343098a07d35170348222bc50ca5
|8,0=>0x36502e360a0df7fb95ae0b803f1f4fe8097c66b8
|9,0=>0xb
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 9 (j%128);fld (pmP (k/32)) 22 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_107 7 roots_107 ops++addP pm 1 dom_171 7 roots_171 ops++addP pm 2 dom_227 7 roots_227 ops++addP pm 3 dom_234 7 roots_234 ops++addP pm 4 dom_203 6 roots_203 ops++addP pm 5 dom_233 6 roots_233 ops++addP pm 6 dom_163 5 roots_163 ops++addP pm 7 dom_169 5 roots_169 ops++addP pm 8 dom_195 5 roots_195 ops++addP pm 9 dom_202 5 roots_202 ops++addP pm 10 dom_225 5 roots_225 ops++addP pm 11 dom_226 5 roots_226 ops++addP pm 12 dom_43 4 roots_43 ops++addP pm 13 dom_75 4 roots_75 ops++addP pm 14 dom_99 4 roots_99 ops++addP pm 15 dom_105 4 roots_105 ops++addP pm 16 dom_106 4 roots_106 ops++addP pm 17 dom_139 4 roots_139 ops++addP pm 18 dom_232 4 roots_232 ops++addP pm 19 dom_161 4 roots_161 ops++addP pm 20 dom_162 4 roots_162 ops++addP pm 21 dom_194 4 roots_194 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_235 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_107 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_171 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_227 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_234 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_203 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_233 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h6;exact cpcs (by decide +kernel) lowS_163 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h7;exact cpcs (by decide +kernel) lowS_169 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h8;exact cpcs (by decide +kernel) lowS_195 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h9;exact cpcs (by decide +kernel) lowS_202 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h10;exact cpcs (by decide +kernel) lowS_225 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h11;exact cpcs (by decide +kernel) lowS_226 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h12;exact cpcs (by decide +kernel) lowS_43 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h13;exact cpcs (by decide +kernel) lowS_75 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h14;exact cpcs (by decide +kernel) lowS_99 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h15;exact cpcs (by decide +kernel) lowS_105 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h16;exact cpcs (by decide +kernel) lowS_106 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h17;exact cpcs (by decide +kernel) lowS_139 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h18;exact cpcs (by decide +kernel) lowS_232 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h19;exact cpcs (by decide +kernel) lowS_161 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h20;exact cpcs (by decide +kernel) lowS_162 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h21;exact cpcs (by decide +kernel) lowS_194 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_107 7 s (0,roots_107.map (·&&&dom_107)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_235 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_107 h
def symsG:List (List (Nat×Nat)):=[[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_235==dom_235)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_235 gM v ys):RunD true dom_235 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_235 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 3 i = true) ∧ (∀ i, 0 ≤ i → i < 23 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 5 i = true) ∧ (∀ i, 48 ≤ i → i < 96 → Z 5 i = true) ∧ (∀ i, 96 ≤ i → i < 144 → Z 5 i = true) ∧ (∀ i, 144 ≤ i → i < 188 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 6 i = true) ∧ (∀ i, 48 ≤ i → i < 96 → Z 6 i = true) ∧ (∀ i, 96 ≤ i → i < 144 → Z 6 i = true) ∧ (∀ i, 144 ≤ i → i < 192 → Z 6 i = true) ∧ (∀ i, 192 ≤ i → i < 240 → Z 6 i = true) ∧ (∀ i, 240 ≤ i → i < 288 → Z 6 i = true) ∧ (∀ i, 288 ≤ i → i < 336 → Z 6 i = true) ∧ (∀ i, 336 ≤ i → i < 384 → Z 6 i = true) ∧ (∀ i, 384 ≤ i → i < 422 → Z 6 i = true) ∧ (∀ i, 0 ≤ i → i < 48 → Z 7 i = true) ∧ (∀ i, 48 ≤ i → i < 96 → Z 7 i = true) ∧ (∀ i, 96 ≤ i → i < 144 → Z 7 i = true) ∧ (∀ i, 144 ≤ i → i < 155 → Z 7 i = true) ∧ (∀ i, 0 ≤ i → i < 18 → Z 8 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 9 i = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 3) 1 0 = true)
  · exact span_ok (by decide +kernel : span (Z 4) 23 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 48 48 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 48 96 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 44 144 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 48 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 96 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 144 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 192 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 240 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 288 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 48 336 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 38 384 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 48 0 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 48 48 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 48 96 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 11 144 = true)
  · exact span_ok (by decide +kernel : span (Z 8) 18 0 = true)
  · exact span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := zall.1
private theorem z4_0 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := zall.2.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 48 → Z 5 i = true := zall.2.2.1
private theorem z5_1 : ∀ i, 48 ≤ i → i < 96 → Z 5 i = true := zall.2.2.2.1
private theorem z5_2 : ∀ i, 96 ≤ i → i < 144 → Z 5 i = true := zall.2.2.2.2.1
private theorem z5_3 : ∀ i, 144 ≤ i → i < 188 → Z 5 i = true := zall.2.2.2.2.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := zall.2.2.2.2.2.2.1
private theorem z6_1 : ∀ i, 48 ≤ i → i < 96 → Z 6 i = true := zall.2.2.2.2.2.2.2.1
private theorem z6_2 : ∀ i, 96 ≤ i → i < 144 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.1
private theorem z6_3 : ∀ i, 144 ≤ i → i < 192 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.1
private theorem z6_4 : ∀ i, 192 ≤ i → i < 240 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.2.1
private theorem z6_5 : ∀ i, 240 ≤ i → i < 288 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z6_6 : ∀ i, 288 ≤ i → i < 336 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z6_7 : ∀ i, 336 ≤ i → i < 384 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z6_8 : ∀ i, 384 ≤ i → i < 422 → Z 6 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z7_0 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z7_1 : ∀ i, 48 ≤ i → i < 96 → Z 7 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z7_2 : ∀ i, 96 ≤ i → i < 144 → Z 7 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z7_3 : ∀ i, 144 ≤ i → i < 155 → Z 7 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z8_0 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := zall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_235 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z3_0 i (Nat.zero_le i) hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact (if h : i < 48 then z5_0 i (Nat.zero_le i) h else (if h : i < 96 then z5_1 i (by omega) h else (if h : i < 144 then z5_2 i (by omega) h else z5_3 i (by omega) hi)))
  · exact (if h : i < 48 then z6_0 i (Nat.zero_le i) h else (if h : i < 96 then z6_1 i (by omega) h else (if h : i < 144 then z6_2 i (by omega) h else (if h : i < 192 then z6_3 i (by omega) h else (if h : i < 240 then z6_4 i (by omega) h else (if h : i < 288 then z6_5 i (by omega) h else (if h : i < 336 then z6_6 i (by omega) h else (if h : i < 384 then z6_7 i (by omega) h else z6_8 i (by omega) hi))))))))
  · exact (if h : i < 48 then z7_0 i (Nat.zero_le i) h else (if h : i < 96 then z7_1 i (by omega) h else (if h : i < 144 then z7_2 i (by omega) h else z7_3 i (by omega) hi)))
  · exact z8_0 i (Nat.zero_le i) hi
  · exact z9_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD true dom_235 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_235 roots_235 goal_235 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_235
theorem lowS_235:Lower true dom_235 roots_235 goal_235 10:=S_235.noCircuit
def isoMvS_210:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32)]
theorem lowS_210:Lower true dom_210 roots_210 goal_210 7:=lower_iso_b isoMvS_210 (by decide +kernel) lowS_178
theorem lowS_211:Lower true dom_211 roots_211 goal_211 8:=lower_slice_b [(0xa000a00000000000a000a00000000000a000a00000000000a000a,128,129)] (by decide +kernel) lowS_210
theorem lowS_242:Lower true dom_242 roots_242 goal_242 8:=lower_slice_b [(0x5000500050005000000000000000000050005000500050000000000000000,2,66)] (by decide +kernel) lowS_178
def isoMvS_241:List (Nat×Nat):=[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_241:Lower true dom_241 roots_241 goal_241 7:=lower_iso_b isoMvS_241 (by decide +kernel) lowS_227
def isoMvS_240:List (Nat×Nat):=[(0xffffffff00000000ffffffff00000000,96),(0xff00ff00ff00ff00ff00ff00ff00ff00,120),(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0,60),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)]
theorem lowS_240:Lower true dom_240 roots_240 goal_240 5:=lower_iso_b isoMvS_240 (by decide +kernel) lowS_54
namespace S_243
def pG:List (Nat×Nat):=[(1,33),(1,129),(2,18),(2,34),(2,66),(2,130),(3,19),(3,35),(3,67),(3,131),(16,18),(16,48),(16,80),(16,144),(17,19),(17,49),(17,81),(17,145),(32,33),(32,34),(32,48),(32,160),(64,66),(64,80),(64,192),(65,67),(65,81),(65,97),(65,193),(96,97),(96,98),(96,112),(96,224),(128,129),(128,130),(128,144),(128,160),(128,192)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3fffffffff
def xsM:=roots_243.map (·&&&dom_243)
def gM:=goal_243&&&dom_243
def NN:Nat→Nat
|5=>0xc
|6=>0x11
|7=>0xb
|8=>3
|9=>1
|_=>0
def HT:Nat→Nat→Nat
|5,0=>0xac4388b44e697b0682005db355915031b0416b480fe660e8b602ec201945
|6,0=>0xf5f22c8b3ab9b8ba63639189176ce47452f6433e642c05ecf951e902e7b82962d1c0711abe5132b612e59
|7,0=>0xdf087c4290b14d376e23715fd6b15e66fc26535b21a9c09e8906d9e
|8,0=>0x762ce12792104eb
|9,0=>0x7a9f6
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf000f000f000f000f000f000f000f000f0000000f0000000f0000000f000000000000f000f00000000000f000f00000000000f000e00000000000f000ee000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0000000000000000f000f000f000f0000000000000000000f000c000f000cf000f000f000f000f000f000f000f000c000c000c000c000c000c000c000c00000000000000000000000000000000f000e000f000e000f000e000f000ef0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000f000e000f000e000f000e000f000e000f000e000f000e000f000e000f000e0000000000000000f000f000f000f0000000000000000000f000e000f000e0000f0000000f0000000f0000000f0000000e0000000e0000000e0000000ef000f000f000f0000000000000000000f000f000f000f0000000000000000f000f00000000000f000f00000000000f000f00000000000f000f00000000f000f000f000f000f000f000f000f00000000000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000cf000a000f000a000f000a000f000a000f000a000f000a000f000a000f000af0005000f0005000f0005000f0005000f0004000f0004000f0004000f0004
|0,1=>0xe0000000e0000000e0000000e0000000e0000000e0000000e0000000e3000300030003000300030003000300030000000300000003000000030000f000f000f000f000f000f000f000f000e000e000e000e000e000e000e000e0000500000005000000050000000500000004000000040000000400000004f000f000f000f000f000f000f000f000f000c000f000c000f000c000f000cf000c000f000c000f000c000f000c000f000c000f000c000f000c000f000c3000200030002000300020003000200030002000300020003000200030002f000f000f000f000f000f000f000f000f000a000f000a000f000a000f000aa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000af000f000f000f000f000f000f000f000f000e000f000e000f000e000f000e3000300030003000300030003000300030002000300020003000200030002
|_,_=>0
def sP:Nat→Nat
|0=>0x5bca41bc224148378a8522473120921a5e2614890886a291221a225209a81bca448c228148b7b50510da97148b6a54410da9394821a0c523d682a4434388d1ad2c291694288910d0729061118a418820
|1=>0x10ec329049d14924d46b292434bc562924348b2329122414924bc4b290411bca44886dc0ca448448291211896492443b30a448c41b94817896520d694124910d8522443428a410da98948d1ad3629255
|2=>0x65224521949248aa520a434bc652092129249
|_=>0
def sO:Nat→Nat→Nat
|5,0=>0x20b0ed86ac2f614b09143cc18609303180cc006
|6,0=>0xb2755ba9593ec996493a2dd08e7e63bb9c58d4e6372e3955c9ce477
|7,0=>0x3f5deecf07744385db6cd4767331dd80eb97
|8,0=>0x445e14f046
|9,0=>0x1186
|_,_=>0
def wAt:=mkWire dB 27 244 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 5 13
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 6 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x894c91894c9b171d54891891a54c96a5189149b171d54891a20894c9c251b51495a51891491a51894890891a54c908b1a54c91051854c9b177891a51a20894c91a10894c91a56a514998b1854c96a51a51891490891891a54c91a26a5189149
|1=>0x4891a54c91d54896a71491894897891a578b1a50894c91891a51a54c91b5149
|_=>0
def oO:Nat→Nat→Nat
|5,0=>0x108200400801001102004000800000000
|6,0=>0x393720d8d99b035a6a8d39a4342678cd99832a648c798c3
|7,0=>0x140a714c294520a31442845009f13c2
|8,0=>0x150698d21
|9,0=>0x550
|_,_=>0
def PO:=mkPO wAt oP oO 12 5 31 11
def pmP:Nat→Nat
|0=>0xcbfca9c3f8bf53f53b43f33f33b32c30b30827f23f20820013f13b0bf09103f03602800b008003001000
|_=>0
def pmB:Nat→Nat→Nat
|5,0=>0x680000440060000
|6,0=>0x105a6680909928a369203
|7,0=>0x6dd8d5699bbe8b
|8,0=>0x26ab
|9,0=>7
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 5 (j%128);fld (pmP (k/32)) 12 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_179 8 roots_179 ops++addP pm 1 dom_211 8 roots_211 ops++addP pm 2 dom_242 8 roots_242 ops++addP pm 3 dom_115 7 roots_115 ops++addP pm 4 dom_227 7 roots_227 ops++addP pm 5 dom_241 7 roots_241 ops++addP pm 6 dom_114 5 roots_114 ops++addP pm 7 dom_225 5 roots_225 ops++addP pm 8 dom_226 5 roots_226 ops++addP pm 9 dom_240 5 roots_240 ops++addP pm 10 dom_99 4 roots_99 ops++addP pm 11 dom_113 4 roots_113 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_243 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_179 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_211 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_242 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_115 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_227 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_241 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h6;exact cpcs (by decide +kernel) lowS_114 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h7;exact cpcs (by decide +kernel) lowS_225 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h8;exact cpcs (by decide +kernel) lowS_226 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h9;exact cpcs (by decide +kernel) lowS_240 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h10;exact cpcs (by decide +kernel) lowS_99 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h11;exact cpcs (by decide +kernel) lowS_113 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_179 8 s (0,roots_179.map (·&&&dom_179)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_243 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_179 h
def symsG:List (List (Nat×Nat)):=[[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_243==dom_243)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_243 gM v ys):RunD true dom_243 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_243 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 12 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 17 → Z 6 i = true) ∧ (∀ i, 0 ≤ i → i < 11 → Z 7 i = true) ∧ (∀ i, 0 ≤ i → i < 3 → Z 8 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 9 i = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 5) 12 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 17 0 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 11 0 = true)
  · exact span_ok (by decide +kernel : span (Z 8) 3 0 = true)
  · exact span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := zall.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := zall.2.1
private theorem z7_0 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := zall.2.2.1
private theorem z8_0 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := zall.2.2.2.1
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := zall.2.2.2.2
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_243 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
  · exact z7_0 i (Nat.zero_le i) hi
  · exact z8_0 i (Nat.zero_le i) hi
  · exact z9_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD true dom_243 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_243 roots_243 goal_243 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_243
theorem lowS_243:Lower true dom_243 roots_243 goal_243 10:=S_243.noCircuit
def isoMvS_249:List (Nat×Nat):=[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]
theorem lowS_249:Lower true dom_249 roots_249 goal_249 10:=lower_iso_b isoMvS_249 (by decide +kernel) lowS_235
theorem lowS_218:Lower true dom_218 roots_218 goal_218 8:=lower_slice_b [(0x5000500000000000500050000000000050005000000000005000500,64,72)] (by decide +kernel) lowS_210
def isoMvS_248:List (Nat×Nat):=[(0xffffffff000000000000000000000000ffffffff00000000,32),(0xffff0000ffff0000ffff0000ffff0000,112),(0xff00ff00ff00ff00ff00ff00ff00ff00,120),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,124),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)]
theorem lowS_248:Lower true dom_248 roots_248 goal_248 7:=lower_iso_b isoMvS_248 (by decide +kernel) lowS_115
namespace S_250
def pG:List (Nat×Nat):=[(2,18),(2,34),(2,66),(2,130),(8,72),(10,26),(10,42),(10,74),(10,138),(16,18),(16,48),(16,80),(16,144),(24,26),(24,56),(24,88),(24,152),(32,34),(32,48),(32,160),(40,42),(40,56),(40,104),(40,168),(64,66),(64,72),(64,80),(64,192),(96,98),(96,104),(96,112),(96,224),(128,130),(128,144),(128,160),(128,192),(136,138),(136,152),(136,168),(136,200)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0xffffffffff
def xsM:=roots_250.map (·&&&dom_250)
def gM:=goal_250&&&dom_250
def NN:Nat→Nat
|4=>1
|5=>0x13
|6=>0x15
|7=>9
|8=>2
|9=>1
|_=>0
def HT:Nat→Nat→Nat
|4,0=>0x4e499
|5,0=>0xd0482aa60f6fc1a6adff617b25239a518ce504364df814663928d591b0f4146d10e250079cd05bb801cd301c9700d8c
|6,0=>0xdf50d9417488b807851d65299617b25f50c5b9ea48154408ac38e753813e2c8cc20ad016cd715b6c1487a12e2c0da1f08bf301055
|7,0=>0x802327d2d6725855895039f5b166af13fce12ebf11aa7
|8,0=>0x4493412b8d
|9,0=>0xef2e1
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080a0a08080a0a08080a0a080941414141414141414141414141414141414141014141410141414101414141282828282828282828282828282828282820282028202820282028202820282505050505050505050505050505050505050000050500000505000005050000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0808080808080808080808080808080800014140000141400001414000014140000141000001410000014100000141282820202828202028282020282820202828202028282020282820202828202505050505050505050505050505050500000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a0a0a000a0a0a000a0a0a0101010101010101010101010101010101010101010101010101010101010101000000002828282800000000282828280000000028282820000000002828282505050505050505000000000000000005050505050505050000000000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400001414000014140000141400001414000000000000000000000000000000000002828282028282820282828202828282101010101010101010101010101010101010100010101000101010001010100
|0,1=>0x20202020202020202020202020202020202000002020000020200000202000040404040404040404040404040404040400040004000400040004000400040000000000000000000000000000000000000282000002820000028200000282000000000000000000000000000000000050004000500040005000400050004a000a0a0a000a0a0a000a0a0a000a0a0a000a080a000a080a000a080a000a0901010101010101010101010101010101414141014141410141414101414141280028002800280028002800280028002800280028002800280028002800280000000000000000000000000000000001010100010101000101010001010100a000a000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a080a000a000a0a0a0901410141014101410141014101410141014101010141010101410101014101282800002828000028280000282800002828282028282820282828202828282505050505050505050505050505050505000500050005000500050005000500a080a080a080a080a080a080a080a080a080a080a080a080a080a080a080a0800000000000000014141414141414140000000000000000141414101414141282828202828282028282820282828202828282028282820282828202828282000000005050505000000000505050500000000050504040000000005050404
|0,2=>0xa0a00000a0a00000a0a00000a0a0000080800000808000008080000080800000000000000000000000000000001414140014141400141414001414140000800080008000800080008000800080008000000080000000800000008000505050005050500050505000505050005050500050505000505050005050500
|_,_=>0
def sP:Nat→Nat
|0=>0x8710320c1c62442021905c420218e4040c818e28320608e4840c80863841930881440c80935840c620c5432141824840c24480040d30880032063424840864484040c80890040c80803c420608e1440cb3493040c82ca2442021c61440c2040
|1=>0x2c93040c620231d10320218f3840c808651c10320609b10320608e11920218f40464808c19010308819a1032141823840c818d08f1192021901032021c60040c81822840c22062ce1030862480440c85021801030881981032063423840c818d
|2=>0x2040c26460840c62141840d92023061032023071036482c22440c85021891036480867c40d92023063c40d920218f2040c64c24421032067821032063440d9
|_=>0
def sO:Nat→Nat→Nat
|4,0=>5
|5,0=>0x1c58d6c6562fb1658a6c4d623b105876c35617b0a5846c1d60bb045816c056
|6,0=>0xfd67b3bbddd0ee266e3355d9cec8660bae9d68cad753b281d32e927463215cfce777
|7,0=>0x13a799bcb1e4af1d88b3c3de12d036
|8,0=>0x290d417
|9,0=>0x14e6
|_,_=>0
def wAt:=mkWire dB 36 251 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 6 13
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 6 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|0=>0x8d54196484b092d948193c3cc19202471b5025921342d419648602d2065909448c965086461e502592180bc8196424d0950659210945419648421931948096504f0f30648093c3cf653064809384cd09506592151c54260865921383cd09506592120246092d948190864d0b2d94819
|1=>0x6484809319480918248190865921306c809306480930648094c25919506d92150659212024609206533320259193d94c19202598d2c2c81934254196484f0f30648093c3cc192024689808d909
|_=>0
def oO:Nat→Nat→Nat
|5,0=>0x610a2140208310600c0180300600c0180300600c010811002000
|6,0=>0x553a473ce784c392718e19c037a6e8db9b43626b8d59a834a688cf99c3
|7,0=>0x682cc590b11602bc570ad1582
|8,0=>0x358ea1
|9,0=>0x6c0
|_,_=>0
def PO:=mkPO wAt oP oO 14 6 63 11
def pmP:Nat→Nat
|0=>0x1c3fe0be0fcb7e43f19f8c3857e28c100065027e13d09202fc0c003f01f00f405202301080800300100030010006000
|_=>0
def pmB:Nat→Nat→Nat
|5,0=>0x19a031800000000000035260
|6,0=>0xc1200c504703856453ec58a4b2
|7,0=>0x19d3b1be5dd5
|8,0=>0x1d8
|9,0=>0xc
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 5 (j%128);fld (pmP (k/32)) 13 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_218 8 roots_218 ops++addP pm 1 dom_242 8 roots_242 ops++addP pm 2 dom_122 7 roots_122 ops++addP pm 3 dom_234 7 roots_234 ops++addP pm 4 dom_248 7 roots_248 ops++addP pm 5 dom_178 7 roots_178 ops++addP pm 6 dom_210 7 roots_210 ops++addP pm 7 dom_114 5 roots_114 ops++addP pm 8 dom_226 5 roots_226 ops++addP pm 9 dom_240 5 roots_240 ops++addP pm 10 dom_106 4 roots_106 ops++addP pm 11 dom_120 4 roots_120 ops++addP pm 12 dom_232 4 roots_232 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_250 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_218 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_242 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_122 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_234 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_248 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_178 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h6;exact cpcs (by decide +kernel) lowS_210 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h7;exact cpcs (by decide +kernel) lowS_114 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h8;exact cpcs (by decide +kernel) lowS_226 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h9;exact cpcs (by decide +kernel) lowS_240 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h10;exact cpcs (by decide +kernel) lowS_106 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h11;exact cpcs (by decide +kernel) lowS_120 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h12;exact cpcs (by decide +kernel) lowS_232 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_218 8 s (0,roots_218.map (·&&&dom_218)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_250 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_218 h
def symsG:List (List (Nat×Nat)):=[[(0xffff0000ffff0000ffff0000ffff0000,112)],[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff0000ffff0000ffff0000ffff0000,112),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0xffff0000ffff0000ffff0000ffff0000,112),(0xcccccccccccccccccccccccccccccccc,126)],[(0xcccccccccccccccccccccccccccccccc,126)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_250==dom_250)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_250 gM v ys):RunD true dom_250 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_250 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 4 i = true) ∧ (∀ i, 0 ≤ i → i < 19 → Z 5 i = true) ∧ (∀ i, 0 ≤ i → i < 21 → Z 6 i = true) ∧ (∀ i, 0 ≤ i → i < 9 → Z 7 i = true) ∧ (∀ i, 0 ≤ i → i < 2 → Z 8 i = true) ∧ (∀ i, 0 ≤ i → i < 1 → Z 9 i = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact span_ok (by decide +kernel : span (Z 4) 1 0 = true)
  · exact span_ok (by decide +kernel : span (Z 5) 19 0 = true)
  · exact span_ok (by decide +kernel : span (Z 6) 21 0 = true)
  · exact span_ok (by decide +kernel : span (Z 7) 9 0 = true)
  · exact span_ok (by decide +kernel : span (Z 8) 2 0 = true)
  · exact span_ok (by decide +kernel : span (Z 9) 1 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := zall.1
private theorem z5_0 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := zall.2.1
private theorem z6_0 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := zall.2.2.1
private theorem z7_0 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := zall.2.2.2.1
private theorem z8_0 : ∀ i, 0 ≤ i → i < 2 → Z 8 i = true := zall.2.2.2.2.1
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := zall.2.2.2.2.2
theorem checked (s:Nat) (hs:s≤9):∀ i<NN s,bar dom_250 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z4_0 i (Nat.zero_le i) hi
  · exact z5_0 i (Nat.zero_le i) hi
  · exact z6_0 i (Nat.zero_le i) hi
  · exact z7_0 i (Nat.zero_le i) hi
  · exact z8_0 i (Nat.zero_le i) hi
  · exact z9_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 5=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤9) (h:RunD true dom_250 gM s xsM):False:=by
  have hmin:5≤s:=by have hl:=run_len h;change 6≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_250 roots_250 goal_250 10:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_250
theorem lowS_250:Lower true dom_250 roots_250 goal_250 10:=S_250.noCircuit
namespace S_251
def pG:List (Nat×Nat):=[(1,9),(1,33),(1,129),(2,18),(2,34),(2,66),(2,130),(3,11),(3,19),(3,35),(3,67),(3,131),(8,9),(8,72),(10,11),(10,26),(10,42),(10,74),(10,138),(16,18),(16,48),(16,80),(16,144),(17,19),(17,25),(17,49),(17,81),(17,145),(24,25),(24,26),(24,56),(24,88),(24,152),(32,33),(32,34),(32,48),(32,160),(40,41),(40,42),(40,56),(40,104),(40,168),(64,66),(64,72),(64,80),(64,192),(65,67),(65,73),(65,81),(65,97),(65,193),(96,97),(96,98),(96,104),(96,112),(96,224),(128,129),(128,130),(128,144),(128,160),(128,192),(136,137),(136,138),(136,152),(136,168),(136,200)]
def r1G:=pG.map Prod.fst
def r2G:=pG.map Prod.snd
def mpG:=0x3ffffffffffffffff
def xsM:=roots_251.map (·&&&dom_251)
def gM:=goal_251&&&dom_251
def NN:Nat→Nat
|11=>1
|_=>0
def HT:Nat→Nat→Nat
|11,0=>0xff75e
|_,_=>0
def dB:Nat→Nat→Nat
|0,0=>0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
|_,_=>0
def sP:Nat→Nat
|0=>0x1ac688
|_=>0
def sO:Nat→Nat→Nat
|11,0=>7
|_,_=>0
def wAt:=mkWire dB 7 252 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def SS:=mkSS wAt sP sO 3 3
def SD (s j:Nat):=(SS s j).map (fun w=>(w,projBit r1G w,projBit r2G w))
def hAt (s i:Nat):=fld (HT s (i/128)) 20 (i%128)
def idxH (s h:Nat):=bsr (hAt s) h 3 0 (NN s)
def idx (s:Nat) (zs:List Nat):=idxH s (hk 0 zs)
def oP:Nat→Nat
|_=>0
def oO:Nat→Nat→Nat
|_,_=>0
def PO:=mkPO wAt oP oO 8 3 7 1
def pmP:Nat→Nat
|0=>0xfc0
|_=>0
def pmB:Nat→Nat→Nat
|11,0=>1
|_,_=>0
def PM (s j:Nat):=let k:=fld (pmB s (j/128)) 1 (j%128);fld (pmP (k/32)) 6 (k%32)
def mkPools (s i:Nat):List (Nat×Nat×(Nat×List Nat)):=let pm:=PM s i;if pm==0 then [] else let ops:=PO s i;
addP pm 0 dom_123 10 roots_123 ops++addP pm 1 dom_187 10 roots_187 ops++addP pm 2 dom_235 10 roots_235 ops++addP pm 3 dom_243 10 roots_243 ops++addP pm 4 dom_249 10 roots_249 ops++addP pm 5 dom_250 10 roots_250 ops
def mkCut (s i:Nat) (g:Nat×Nat×Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPoolG e.1 e.2.1 (s-1) e.2.2 g zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬RunD true dom_251 gM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h;split at h
  · simp at h
  · rw [List.any_eq_true] at h;obtain ⟨e,he,hchk⟩:=h;simp only [List.mem_append,or_assoc] at he
    rcases he with h0|h1|h2|h3|h4|h5
    · obtain ⟨_,rfl⟩:=mem_addP h0;exact cpcs (by decide +kernel) lowS_123 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h1;exact cpcs (by decide +kernel) lowS_187 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h2;exact cpcs (by decide +kernel) lowS_235 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h3;exact cpcs (by decide +kernel) lowS_243 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h4;exact cpcs (by decide +kernel) lowS_249 _ g hchk
    · obtain ⟨_,rfl⟩:=mem_addP h5;exact cpcs (by decide +kernel) lowS_250 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool dom_123 10 s (0,roots_123.map (·&&&dom_123)) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬RunD true dom_251 gM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_123 h
def symsG:List (List (Nat×Nat)):=[[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256&&(applyMoves ms dom_251==dom_251)&&(applyMoves ms gM==gM))=true:=by decide +kernel
def ori (zs:List Nat):=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_251 gM v ys):RunD true dom_251 gM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP dom_251 gM mpG SD SS NN hAt idxH ori 0 mkPools s
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem zall : (∀ i, 0 ≤ i → i < 1 → Z 11 i = true) := by
  exact span_ok (by decide +kernel : span (Z 11) 1 0 = true)
private theorem z11_0 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := zall
theorem checked (s:Nat) (hs:s≤11):∀ i<NN s,bar dom_251 gM mpG SD SS NN hAt idxH ori 0 mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPoolG e.1 e.2.1 (s'-1) e.2.2 g zs) s i=true;rw [←barP_eq];interval_cases s
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · simp [NN] at hi
  · exact z11_0 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=cutRoot s xsM||found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 6 6=true:=by decide +kernel
theorem proper_failG:∀ zs∈xsM.sublists,zs≠xsM→unorientedCov pG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s≤11) (h:RunD true dom_251 gM s xsM):False:=by
  have hmin:6≤s:=by have hl:=run_len h;change 7≤s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [Bool.or_eq_true] at hr
  rcases hr with hcut|hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_251 roots_251 goal_251 12:=lower_of_search (pairs:=pG) (by decide +kernel) proper_failG noRunFull
end S_251
theorem lowS_251:Lower true dom_251 roots_251 goal_251 12:=S_251.noCircuit
theorem lowS_255:Lower true dom_255 roots_255 goal_255 13:=lower_slice_b [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,16,20)] (by decide +kernel) lowS_251
theorem goal_eq_f : ∀ r : Fin 256, goal_255.testBit r.val = (fun x : Fin 8 → Bool => decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) (pt8 r.val) := by
  decide +kernel

theorem lb_with_not (gates : List Gate) (o : ℕ)
    (hfan : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = (fun x : Fin 8 → Bool => decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) x)
    (hhas : ∃ g ∈ gates, isNotGate g = true) : 14 ≤ gates.length := by
  obtain ⟨g, hg, hgn⟩ := hhas
  have hout : (execN gates xs256).getD o 0 &&& mask256 = goal_255 &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit gates xs256 r hlt (fun g' hg' => (hfan g' hg').1)
      have h2 := congrArg (fun l => l.getD o false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN gates xs256).map (·.testBit r)).getD o false =
          ((execN gates xs256).getD o 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN gates xs256)[o]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt8 r)).trans (goal_eq_f ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hsup0 : ∀ v ∈ xs256, Avail true mask256 xs256 v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach true gates xs256 hfan (fun h => Bool.noConfusion h) 0 xs256 xs256 rfl hsup0
  have hav_out : Avail true mask256 bank ((execN gates xs256).getD o 0) := by
    by_cases hi : o < (execN gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := lowS_255 p bank hr (avail_of_eq hout hav_out)
  have hlt := countP_not_lt hg hgn
  omega

def witGates : List PEqualNP.CircuitLowerBounds.Gate := [{ op := GateOp.or, inputs := [5, 7] }, { op := GateOp.or, inputs := [0, 6] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [10, 4] }, { op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [12, 7] }, { op := GateOp.or, inputs := [12, 0] }, { op := GateOp.and, inputs := [3, 9] }, { op := GateOp.and, inputs := [14, 8] }, { op := GateOp.and, inputs := [11, 13] }, { op := GateOp.and, inputs := [4, 10] }, { op := GateOp.or, inputs := [15, 16] }, { op := GateOp.or, inputs := [19, 17] }, { op := GateOp.or, inputs := [20, 18] }]

theorem wit_mono : ∀ g ∈ witGates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def b2n (b : Bool) : Nat := if b then 1 else 0
theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
theorem b2n_testBit0 (b : Bool) : (b2n b).testBit 0 = b := by cases b <;> rfl
theorem testBit0_b2n_add (b : Bool) (m : Nat) : (b2n b + 2 * m).testBit 0 = b := by
  cases b <;> simp [b2n, Nat.testBit_zero]
theorem testBit_succ_b2n_add (b : Bool) (m k : Nat) : (b2n b + 2 * m).testBit (k + 1) = m.testBit k := by
  cases b <;> simp [b2n, Nat.testBit_succ]
  have : (1 + 2 * m) / 2 = m := by omega
  rw [this]

def natOfBits8 (x : Fin 8 → Bool) : Nat :=
  b2n (x 0) + 2 * (b2n (x 1) + 2 * (b2n (x 2) + 2 * (b2n (x 3) + 2 * (b2n (x 4) + 2 * (b2n (x 5) + 2 * (b2n (x 6) + 2 * b2n (x 7)))))))

theorem natOfBits8_lt (x : Fin 8 → Bool) : natOfBits8 x < 256 := by
  have h0 := b2n_le (x 0); have h1 := b2n_le (x 1); have h2 := b2n_le (x 2); have h3 := b2n_le (x 3)
  have h4 := b2n_le (x 4); have h5 := b2n_le (x 5); have h6 := b2n_le (x 6); have h7 := b2n_le (x 7)
  unfold natOfBits8; omega

theorem pt8_natOfBits8 (x : Fin 8 → Bool) : pt8 (natOfBits8 x) = x := by
  funext i
  fin_cases i <;> simp only [pt8, natOfBits8, testBit0_b2n_add, testBit_succ_b2n_add, b2n_testBit0] <;> rfl

theorem wit_eval : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨witGates, 21⟩ (List.ofFn x) = (fun x : Fin 8 → Bool => decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) x := by
  have hwit : (execN witGates xs256).getD 21 0 &&& mask256 = goal_255 &&& mask256 := by decide +kernel
  intro x
  have hlt : natOfBits8 x < 256 := natOfBits8_lt x
  have hpt : pt8 (natOfBits8 x) = x := pt8_natOfBits8 x
  generalize hr : natOfBits8 x = r at hlt hpt
  have h1 := execN_bit witGates xs256 r hlt (fun g hg => by
    have hm := wit_mono g hg
    rcases hm.1 with h | h <;> simp [h])
  have h2 := congrArg (fun l => l.getD 21 false) h1
  rw [xs256_bits ⟨r, hlt⟩, hpt] at h2
  have hgd : ((execN witGates xs256).map (·.testBit r)).getD 21 false =
      ((execN witGates xs256).getD 21 0).testBit r := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (execN witGates xs256)[21]? with | none => simp | some v => rfl
  rw [hgd] at h2
  have hbit : ((execN witGates xs256).getD 21 0).testBit r = goal_255.testBit r := by
    have hb := congrArg (fun v => v.testBit r) hwit
    simp only [Nat.testBit_and, mask256_bit, hlt, decide_true, Bool.and_true] at hb
    exact hb
  have hres := h2.symm.trans (hbit.trans (goal_eq_f ⟨r, hlt⟩))
  rw [hpt] at hres
  exact hres

theorem main : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hfan _h1not hev
  by_cases hhas : ∃ g ∈ gates, isNotGate g = true
  · have hfan' : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      obtain ⟨h1, h2⟩ := hfan g hg
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1 | h1 <;> simp [h1]
    have hlb : 14 ≤ gates.length := lb_with_not gates o hfan' hev hhas
    refine ⟨witGates, 21, wit_mono, ?_, wit_eval⟩
    have hlen : witGates.length = 14 := rfl
    omega
  · push Not at hhas
    refine ⟨gates, o, ?_, le_rfl, hev⟩
    intro g hg
    obtain ⟨h1, h2⟩ := hfan g hg
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; have := hhas g hg; simp [isNotGate, h1] at this

end PEqualNP.Outside.L_meta_122684_aux

theorem PEqualNP.Outside.L_meta_122684 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := PEqualNP.Outside.L_meta_122684_aux.main
