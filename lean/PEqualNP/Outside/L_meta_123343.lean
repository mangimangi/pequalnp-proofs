import PEqualNP.Defs
import Mathlib.Tactic.Convert

namespace PEqualNP.Outside.L_meta_123343
namespace Size29689

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 154

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 77 := ((x >>> 77) &&& ~~~x).setWidth 77

def cuts (ws : List W) : BitVec 77 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 77) ++ (0 : BitVec 77)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x1ffffffe0c183060c183060c183, 0x1ffffffe00000003060c183060c183060c, 0x3ffffe00000000000001c3870e1c3870e1c3870, 0xfe00000fe00000fe0000000000000000000, 0x7f000007f0000000000408102040810204081, 0x3f800003f800000000000810204081020408102, 0x1fc000000007f004081020408102040810, 0x3f80009122448912244891224, 0x1fc000012244891224489122448]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 77) (w : W) : Prop :=
  w.getLsbD (77 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 77) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 77 + i.val < 154 := by omega
  have h₂ : i.val < 154 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (77 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (77 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 77, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 77) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 154 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 77)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm, or_comm, or_left_comm, or_assoc]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def oldPossible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 154 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 154) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 154) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem oldAtom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : oldPossible ws x := by
  rcases hx with rfl | hx
  · simp [oldPossible]
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem oldPair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    oldPossible ws (x &&& y) ∧ oldPossible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [oldPossible] using oldAtom hy
  rcases hy with rfl | hy
  · simpa [oldPossible] using oldAtom (.inr hx)
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, oldPossible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 154, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [oldPossible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (oldPair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (oldPair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩


def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 154 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 154 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 154 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 154 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (more : ∀ a : W, ∃ b ∈ av, a ≠ b)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 154) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 154 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classifyOld hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) more he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ (fun a => by obtain ⟨b,hb,hne⟩ := more a; exact ⟨b, Finset.mem_insert_of_mem hb, hne⟩) he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def ins (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if w.toNat ≤ x.toNat then w :: x :: xs else x :: ins w xs

def canon : List W → List W
  | [] => []
  | x :: xs => ins x (canon xs)

theorem ins_perm (w : W) (l : List W) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold ins
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap w x xs)

theorem canon_perm (l : List W) : (canon l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons x)

theorem canon_toFinset (l : List W) : (canon l).toFinset = l.toFinset := by
  ext v
  simp only [List.mem_toFinset]
  exact (canon_perm l).mem_iff

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    (!(w == a || w == b || r.contains w)) && (
    ((v == -1) && next extra (canon (w :: r))) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (canon (w :: a :: r))) ||
                       ((v ||| sep b == -1) && next (extra - 1) (canon (w :: b :: r))))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (canon (w :: a :: b :: r))))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (canon (z :: kept)) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa [and_assoc] using hnew
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by
          intro hm
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
        apply ih _ _ ((canon_perm _).nodup_iff.mpr hnd) _ (by rw [canon_toFinset]; exact hl)
        rw [(canon_perm _).length_eq]
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A (u : Fin 3) (v : Fin 6) : Bool := (29689 : ℕ).testBit (6*u.val + v.val)
def posL : List (Fin 3 × Fin 6) := [(0, 0), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2)]
def negL : List (Fin 3 × Fin 6) := [(0, 1), (0, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
def samp (k : Fin 154) : Fin 3 × Fin 6 :=
  if k.val < 77 then negL.getD (k.val % 7) (0,0) else posL.getD ((k.val-77)/7) (0,0)
theorem input_rows : ∀ k : Fin 154,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 154, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 154) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (fun a => by
    let l := rawInputs.getD 0 0
    let r := rawInputs.getD 1 0
    have dl : l ∈ inputs.toFinset := by decide +kernel
    have dr : r ∈ inputs.toFinset := by decide +kernel
    have ne : l ≠ r := by decide +kernel
    by_cases h : a = l
    · exact ⟨r,dr,h ▸ ne⟩
    · exact ⟨l,dl,h⟩) (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

end Size29689

namespace Size29689
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Entry := ℕ × List W
abbrev Tab := ℕ × ℕ × List (List (List Entry))

def hsh (extra : ℕ) (ws : List W) : ℕ := ws.foldl (fun h w => h + w.toNat) extra

def look (t : Tab) (extra : ℕ) (ws : List W) : Bool :=
  match t with
  | (0, _, _) => false
  | (b + 1, c, bs) => decide ((extra, ws) ∈ (bs.getD (hsh extra ws % (b + 1)) []).getD (hsh extra ws / (b + 1) % c) [])

def optO (lv : ℕ → Tab) : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => !(look (lv (k + 1)) extra ws) &&
      (ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch extra (optO lv k) a b r))

def TabOK (k : ℕ) (t : Tab) : Prop := ∀ row ∈ t.2.2, ∀ bk ∈ row, ∀ s ∈ bk, optimized k s.1 s.2 = false

theorem getD_mem {α : Type} {l : List (List α)} {i : ℕ} {x : α} (h : x ∈ l.getD i []) : l.getD i [] ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

theorem look_sound {k : ℕ} {t : Tab} (h : TabOK k t) {extra : ℕ} {ws : List W}
    (hl : look t extra ws = true) : optimized k extra ws = false := by
  rcases t with ⟨_ | b, c, bs⟩
  · simp [look] at hl
  · simp only [look, decide_eq_true_eq] at hl
    exact h _ (getD_mem (getD_mem hl)) _ (getD_mem hl) _ hl

theorem dispatch_mono {extra : ℕ} {next next' : ℕ → List W → Bool} {a b : W} {r : List W}
    (h : ∀ e ws, next e ws = true → next' e ws = true)
    (hd : dispatch extra next a b r = true) : dispatch extra next' a b r = true := by
  simp only [dispatch, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hd ⊢
  obtain ⟨w, hw, h1, h2⟩ := hd
  refine ⟨w, hw, h1, ?_⟩
  rcases h2 with (⟨c, n⟩ | ⟨c, (⟨c2, n⟩ | ⟨c2, n⟩)⟩) | ⟨c, n⟩
  · exact Or.inl (Or.inl ⟨c, h _ _ n⟩)
  · exact Or.inl (Or.inr ⟨c, Or.inl ⟨c2, h _ _ n⟩⟩)
  · exact Or.inl (Or.inr ⟨c, Or.inr ⟨c2, h _ _ n⟩⟩)
  · exact Or.inr ⟨c, h _ _ n⟩

theorem optO_sound (lv : ℕ → Tab) (hlv : ∀ k, TabOK k (lv k)) :
    ∀ k extra ws, optimized k extra ws = true → optO lv k extra ws = true := by
  intro k
  induction k with
  | zero => intro extra ws h; simpa [optimized, optO] using h
  | succ k ih =>
    intro extra ws h
    have hnot : look (lv (k + 1)) extra ws = false := by
      cases hl : look (lv (k + 1)) extra ws
      · rfl
      · have h0 := look_sound (hlv (k + 1)) hl
        rw [h] at h0
        exact absurd h0 (by decide)
    simp only [optO, hnot, Bool.not_false, Bool.true_and]
    simp only [optimized, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨p, hp, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, dispatch_mono (fun e ws' => ih e ws') hd⟩

def w0 : W := 0x1fc00001fffff004081020408102040810
def w1 : W := 0x1ffffffe00000003060c183060c183060c
def w2 : W := 0xfe00000fe00000fe0000000000000000000
def w3 : W := 0x7f000007f01ffffffe0c183060c183060c183
def w4 : W := 0x3f800003f800000000000810204081020408102
def w5 : W := 0x3ffffe00000000000001c3870e1c3870e1c3870
def w6 : W := 0x7f000007f0000000000408102040810204081
def w7 : W := 0x3f800003f8001ffffffe0c183060c183060c183
def w8 : W := 0x1ffffffe0c183060c183060c183
def w9 : W := 0x3ffffffc00001fffff01c3870e1c3870e1c3870
def w10 : W := 0x3fff0003fff0000000000c183060c183060c183
def w11 : W := 0x1fc000000007f004081020408102040810
def w12 : W := 0x1ffffffffff80003060c183060c183060c
def w13 : W := 0x3ffffffc000000007f01c3870e1c3870e1c3870
def w14 : W := 0xfe00000fffff80fe0000000000000000000
def w15 : W := 0x3ffffe0000001fff8001c3870e1c3870e1c3870
def w16 : W := 0x1fff80000000000000000000000
def w17 : W := 0x3fff0003fff01ffffffe0c183060c183060c183
def w18 : W := 0xfe00000ffffffffe0000000000000000000
def w19 : W := 0x1fffff000000000000000000000
def w20 : W := 0x1fc00001fffff01f3e7cf9f3e7cf9f3e7c
def w21 : W := 0x3ffffffc00001fffff01f3e7cf9f3e7cf9f3e7c
def w22 : W := 0x1ffffffffff8001b366cd9b366cd9b366c
def w23 : W := 0xfe00000ffffffffe0c183060c183060c183
def w24 : W := 0xfffc000fe0007ffe4081020408102040810
def w25 : W := 0xffffffffffff80ffb366cd9b366cd9b366c
def w26 : W := 0x3ffffe00000fe00000ffc3870e1c3870e1c3870
def w27 : W := 0x7ffe0007fffffffffe0c183060c183060c183
def w28 : W := 0x3f80fe03f80ffffffffe0c183060c183060c183
def w29 : W := 0x3fffffffffffffff8001f3e7cf9f3e7cf9f3e7c
def w30 : W := 0x3f80fe03f80fe00000fe0810204081020408102
def w31 : W := 0x7ffe0007ffe00000fe0408102040810204081
def w32 : W := 0x3ffffe03ffffe00000fe0c183060c183060c183
def w33 : W := 0x3fff00000000000000000000000000000000000
def w34 : W := 0x3ffffe0000001fff8001f3e7cf9f3e7cf9f3e7c
def w35 : W := 0x1fff8001b366cd9b366cd9b366c
def w36 : W := 0x3fffffffffffe0000001f3e7cf9f3e7cf9f3e7c
def w37 : W := 0xfe00000fffff80ffb366cd9b366cd9b366c
def w38 : W := 0x3ffffe00000fffff80fff3e7cf9f3e7cf9f3e7c
def w39 : W := 0xffffffffe00000fe3060c183060c183060c
def w40 : W := 0x3ffffffc000fe0007fffc3870e1c3870e1c3870
def w41 : W := 0x3ffffe03fffffffffffe0c183060c183060c183
def w42 : W := 0x3fff0003fff0000000000000000000000000000
def w43 : W := 0x3fff000000001fff8001b366cd9b366cd9b366c
def w44 : W := 0x3fff01fc000000007f004081020408102040810
def w45 : W := 0x3fff01ffffffe00000003060c183060c183060c
def w46 : W := 0x3ffffe00000fe00000fe0000000000000000000
def w47 : W := 0x1ffffffe03f8000b162c58b162c58b162c
def w48 : W := 0x3ffffe000000003f8001d3a74e9d3a74e9d3a74
def w49 : W := 0x3f80009122448912244891224
def w50 : W := 0x1ffffffffc000013264c993264c993264c
def w51 : W := 0x3ffffe0000001fc00001e3c78f1e3c78f1e3c78
def w52 : W := 0x1fc000012244891224489122448
def w53 : W := 0x1ffffffffff80013264c993264c993264c
def w54 : W := 0x3ffffe0000001fff8001e3c78f1e3c78f1e3c78
def w55 : W := 0x1fff80012244891224489122448
def w56 : W := 0x1fc0000003fff004081020408102040810
def w57 : W := 0x3ffffffc0000003fff01c3870e1c3870e1c3870
def w58 : W := 0x1ffffffe03f80003060c183060c183060c
def w59 : W := 0xfe00000fe03f80fe0000000000000000000
def w60 : W := 0x3ffffe000000003f8001c3870e1c3870e1c3870
def w61 : W := 0x3f80000000000000000000000
def w62 : W := 0x1fc00001fc07f0162c58b162c58b162c58
def w63 : W := 0x3ffffffc0000003fff01d3a74e9d3a74e9d3a74
def w64 : W := 0x1fc0000003fff00d1a3468d1a3468d1a34
def w65 : W := 0x3ffffffc00001fc07f01e3c78f1e3c78f1e3c78
def w66 : W := 0x1fc00001fc07f004081020408102040810
def w67 : W := 0x1ffffffffff8000b162c58b162c58b162c
def w68 : W := 0xfe00000fffc000fe0000000000000000000
def w69 : W := 0x3ffffe0000001fc00001c3870e1c3870e1c3870
def w70 : W := 0x1fc000000000000000000000000
def w71 : W := 0x3fffffffffffe03f8001f3e7cf9f3e7cf9f3e7c
def w72 : W := 0x3ffffe00000fffc000ffe3c78f1e3c78f1e3c78
def w73 : W := 0xfe00000fffc000ff2244891224489122448
def w74 : W := 0xffffffffe03f80feb162c58b162c58b162c
def w75 : W := 0x3fff000000001fc000012244891224489122448
def w76 : W := 0x3fff01ffffffe03f8000b162c58b162c58b162c
def w77 : W := 0x3fffffffffffffc00001f3e7cf9f3e7cf9f3e7c
def w78 : W := 0x3ffffe00000fe03f80ffd3a74e9d3a74e9d3a74
def w79 : W := 0xfe00000fe03f80fe9122448912244891224
def w80 : W := 0x1ffffffffc000003060c183060c183060c
def w81 : W := 0x3ffffe0000001fff8001d3a74e9d3a74e9d3a74
def w82 : W := 0xffffffffffc000ff3264c993264c993264c
def w83 : W := 0x3fff00000000003f80000000000000000000000
def w84 : W := 0x1fff80009122448912244891224
def w85 : W := 0x3ffffffc00001fc07f01c3870e1c3870e1c3870
def w86 : W := 0x3fff00000000003f80009122448912244891224
def w87 : W := 0x3fff01ffffffffc000013264c993264c993264c
def w88 : W := 0x3fff000000001fc000000000000000000000000
def w89 : W := 0x3ffffe03ffffe00000fe0000000000000000000
def c5_0 : List (List (List Entry)) :=
  [[[], [(0, [w35, w11, w1, w2, w17, w48]), (0, [w11, w1, w2, w17, w48, w34])], [(0, [w8, w11, w22, w2, w10, w29]), (0, [w8, w11, w22, w2, w10, w34]), (0, [w8, w1, w24, w31, w4, w34]), (0, [w8, w1, w24, w6, w30, w34]), (0, [w8, w1, w2, w24, w10, w34]), (0, [w8, w11, w1, w31, w30, w34]), (0, [w8, w11, w1, w2, w34, w32]), (0, [w35, w1, w2, w7, w17, w13]), (0, [w35, w1, w2, w7, w10, w13]), (0, [w8, w62, w1, w2, w10, w63])], [(0, [w1, w2, w3, w4, w13, w21]), (0, [w49, w11, w1, w27, w4, w72]), (0, [w49, w11, w39, w27, w4, w51]), (0, [w1, w2, w3, w4, w63, w65])], [(0, [w20, w1, w2, w6, w7, w13]), (1, [w35, w1, w2, w17, w13]), (0, [w1, w79, w24, w6, w7, w51]), (0, [w11, w1, w79, w31, w7, w51]), (0, [w49, w1, w24, w31, w7, w51])], [(0, [w11, w20, w1, w2, w17, w5]), (0, [w64, w62, w1, w2, w17, w5]), (0, [w49, w1, w2, w17, w13, w65])], [], [(0, [w52, w11, w74, w27, w4, w5]), (0, [w52, w11, w47, w27, w4, w26])], [(0, [w11, w1, w2, w6, w7, w54]), (0, [w56, w1, w2, w6, w7, w51]), (0, [w11, w58, w2, w6, w7, w51]), (0, [w11, w1, w59, w6, w7, w51]), (0, [w47, w73, w24, w6, w7, w5]), (0, [w11, w47, w73, w31, w7, w5]), (0, [w52, w47, w24, w31, w7, w5])], [], [], [], [], [(0, [w52, w11, w1, w2, w17, w71])], [(0, [w11, w22, w2, w3, w7, w5]), (0, [w8, w11, w22, w2, w17, w5]), (0, [w8, w11, w22, w2, w33, w10]), (0, [w8, w11, w22, w2, w10, w5])], [(0, [w11, w22, w2, w27, w4, w5]), (0, [w11, w2, w25, w3, w4, w5]), (0, [w11, w22, w2, w3, w4, w26])]],
   [[(0, [w16, w1, w2, w3, w4, w13])], [(0, [w0, w1, w2, w6, w7, w5]), (0, [w11, w12, w2, w6, w7, w5]), (0, [w11, w1, w14, w6, w7, w5]), (0, [w11, w1, w2, w6, w7, w15]), (0, [w22, w2, w24, w6, w7, w5]), (0, [w11, w22, w2, w31, w7, w5])], [], [(0, [w8, w11, w1, w31, w4, w38]), (0, [w8, w11, w1, w6, w30, w38]), (0, [w8, w11, w1, w2, w10, w38]), (0, [w1, w23, w24, w6, w4, w34]), (0, [w11, w1, w2, w23, w10, w34]), (0, [w8, w24, w39, w6, w4, w34]), (0, [w8, w11, w39, w31, w4, w34]), (0, [w8, w11, w39, w6, w30, w34]), (0, [w8, w11, w2, w39, w10, w34])], [(0, [w11, w47, w2, w3, w4, w77])], [(0, [w11, w1, w79, w6, w28, w51]), (0, [w49, w11, w1, w31, w7, w72]), (0, [w49, w1, w24, w6, w28, w51]), (0, [w49, w24, w39, w6, w7, w51]), (0, [w49, w11, w39, w31, w7, w51])], [(0, [w52, w11, w1, w2, w17, w48])], [], [(0, [w11, w47, w2, w4, w17, w51])], [(0, [w11, w22, w2, w6, w7, w51]), (0, [w11, w47, w2, w6, w7, w65]), (0, [w11, w47, w73, w6, w28, w5]), (0, [w52, w47, w24, w6, w28, w5]), (0, [w52, w24, w74, w6, w7, w5]), (0, [w52, w11, w74, w31, w7, w5]), (0, [w52, w11, w47, w31, w7, w26])], [(0, [w11, w47, w2, w17, w5, w51]), (0, [w49, w11, w50, w2, w17, w48])], [(0, [w8, w11, w50, w2, w10, w63])], [], [(0, [w64, w50, w2, w6, w7, w13])], [(0, [w11, w64, w50, w2, w17, w5])], []],
   [[], [(0, [w11, w22, w2, w3, w4, w5])], [(0, [w11, w22, w2, w6, w28, w5]), (0, [w11, w2, w25, w6, w7, w5]), (0, [w11, w22, w2, w6, w7, w26])], [(0, [w52, w11, w47, w2, w17, w51]), (0, [w49, w11, w50, w2, w17, w77])], [(0, [w11, w1, w23, w6, w4, w38]), (0, [w11, w23, w39, w6, w4, w34]), (0, [w11, w1, w2, w3, w17, w34]), (0, [w11, w1, w2, w3, w10, w34]), (0, [w8, w11, w22, w2, w10, w71])], [(0, [w11, w22, w2, w3, w4, w29]), (0, [w11, w22, w2, w3, w4, w34]), (0, [w1, w2, w24, w3, w4, w34]), (0, [w11, w1, w2, w3, w30, w34]), (0, [w35, w1, w2, w4, w17, w13]), (0, [w62, w1, w2, w3, w4, w63])], [(0, [w1, w2, w6, w7, w13, w21]), (0, [w49, w11, w1, w6, w28, w72]), (0, [w49, w11, w39, w6, w28, w51]), (0, [w1, w2, w6, w7, w63, w65])], [(0, [w35, w11, w1, w2, w17, w13]), (0, [w35, w1, w2, w17, w5, w13]), (0, [w35, w11, w50, w2, w17, w5]), (0, [w52, w64, w1, w2, w17, w13]), (0, [w11, w1, w2, w79, w17, w51]), (0, [w49, w62, w1, w2, w17, w13]), (0, [w11, w50, w22, w2, w17, w5]), (0, [w49, w1, w2, w24, w17, w51])], [], [], [(0, [w52, w11, w74, w6, w28, w5]), (0, [w52, w11, w47, w6, w28, w26])], [(0, [w61, w11, w1, w2, w17, w51]), (0, [w11, w47, w2, w73, w17, w5]), (0, [w52, w47, w2, w24, w17, w5]), (0, [w52, w8, w11, w47, w2, w42])], [(0, [w11, w50, w2, w10, w17, w48]), (0, [w84, w8, w1, w2, w10, w13]), (0, [w49, w8, w1, w2, w10, w85]), (0, [w49, w8, w80, w2, w10, w13]), (0, [w49, w8, w1, w68, w10, w13])], [], [], []],
   [[(0, [w52, w35, w1, w2, w17, w13]), (0, [w49, w11, w50, w2, w17, w13])], [], [], [(0, [w16, w1, w2, w6, w7, w13]), (0, [w11, w22, w2, w6, w17, w5])], [(0, [w16, w11, w1, w2, w17, w5])], [(0, [w8, w11, w1, w2, w10, w29]), (0, [w8, w1, w37, w24, w10, w5]), (0, [w8, w11, w1, w37, w5, w32]), (0, [w11, w1, w2, w3, w7, w34]), (0, [w8, w11, w1, w2, w17, w34]), (0, [w35, w8, w1, w24, w5, w32]), (0, [w8, w11, w1, w2, w10, w34])], [(0, [w11, w1, w2, w3, w4, w38]), (0, [w11, w1, w2, w27, w4, w34]), (0, [w11, w2, w39, w3, w4, w34])], [(0, [w11, w47, w2, w6, w7, w77])], [(0, [w49, w11, w1, w2, w17, w72]), (0, [w49, w11, w1, w2, w51, w41]), (0, [w49, w11, w2, w39, w17, w51])], [], [], [], [(0, [w35, w11, w1, w2, w17, w36]), (0, [w52, w11, w47, w2, w5, w41]), (0, [w52, w11, w2, w74, w17, w5]), (0, [w52, w11, w47, w2, w17, w26])], [(0, [w8, w11, w22, w2, w10, w48]), (0, [w11, w50, w2, w7, w17, w48]), (0, [w11, w50, w2, w7, w10, w48])], [(0, [w11, w50, w2, w3, w4, w63])], [(1, [w11, w50, w2, w17, w48])]],
   [[], [(0, [w11, w1, w47, w2, w17, w51])], [(0, [w8, w11, w53, w2, w10, w5]), (0, [w8, w56, w50, w2, w10, w5]), (0, [w8, w11, w50, w59, w10, w5]), (0, [w8, w11, w50, w2, w10, w60])], [], [(0, [w11, w22, w2, w6, w7, w5])], [(0, [w49, w11, w50, w2, w17, w36])], [(0, [w11, w1, w37, w23, w10, w5]), (0, [w35, w1, w23, w24, w10, w5]), (0, [w35, w8, w24, w39, w10, w5]), (0, [w35, w8, w11, w39, w5, w32]), (0, [w35, w8, w11, w1, w26, w32]), (0, [w8, w64, w1, w2, w10, w65]), (0, [w8, w11, w22, w2, w10, w77])], [(0, [w11, w22, w2, w3, w4, w71])], [(0, [w11, w22, w2, w6, w7, w29]), (0, [w11, w22, w2, w6, w7, w34]), (0, [w1, w2, w24, w6, w7, w34]), (0, [w11, w1, w2, w31, w7, w34]), (0, [w62, w1, w2, w6, w7, w63])], [(0, [w35, w11, w47, w2, w17, w5]), (0, [w11, w47, w22, w2, w17, w5]), (0, [w11, w62, w1, w2, w17, w48])], [(0, [w8, w62, w47, w2, w10, w13]), (0, [w8, w47, w24, w31, w4, w51]), (0, [w8, w47, w24, w6, w30, w51]), (0, [w8, w47, w2, w24, w10, w51]), (0, [w8, w11, w47, w31, w30, w51]), (0, [w8, w11, w47, w2, w51, w32])], [], [], [], [(0, [w8, w50, w79, w24, w10, w5]), (0, [w8, w11, w50, w79, w5, w32]), (0, [w8, w66, w1, w2, w10, w48]), (0, [w8, w11, w80, w2, w10, w48]), (0, [w8, w11, w1, w68, w10, w48]), (0, [w8, w11, w1, w2, w10, w81]), (0, [w49, w8, w50, w24, w5, w32])], [(0, [w84, w1, w2, w3, w4, w13]), (0, [w49, w1, w2, w3, w4, w85]), (0, [w49, w80, w2, w3, w4, w13]), (0, [w49, w1, w68, w3, w4, w13])]]]
def c5_1 : List (List (List Entry)) :=
  [[[(0, [w11, w22, w2, w3, w4, w48]), (0, [w11, w50, w2, w4, w17, w48])], [(0, [w11, w50, w2, w6, w7, w63])], [(0, [w49, w11, w22, w2, w17, w5]), (0, [w11, w50, w2, w17, w5, w48])], [(0, [w8, w11, w22, w2, w10, w13])], [], [], [], [(0, [w8, w1, w37, w31, w4, w13]), (0, [w8, w1, w37, w6, w30, w13]), (0, [w8, w1, w2, w37, w10, w13]), (0, [w35, w11, w23, w39, w10, w5]), (0, [w35, w11, w1, w23, w10, w26]), (0, [w35, w8, w1, w31, w30, w13]), (0, [w35, w8, w1, w2, w32, w13]), (0, [w35, w8, w11, w39, w10, w26]), (0, [w8, w1, w79, w73, w10, w13]), (0, [w52, w8, w1, w79, w32, w13]), (0, [w49, w8, w1, w73, w32, w13])], [(0, [w11, w1, w2, w3, w4, w29]), (0, [w1, w37, w24, w3, w4, w5]), (0, [w11, w1, w37, w3, w30, w5]), (0, [w35, w1, w24, w3, w30, w5]), (0, [w11, w1, w2, w3, w4, w34])], [(0, [w11, w1, w2, w6, w7, w38]), (0, [w11, w1, w2, w6, w28, w34]), (0, [w11, w2, w39, w6, w7, w34])], [(0, [w49, w11, w1, w2, w17, w51])], [(0, [w55, w8, w1, w2, w10, w13]), (0, [w52, w8, w1, w2, w10, w57]), (0, [w52, w8, w58, w2, w10, w13]), (0, [w52, w8, w1, w59, w10, w13]), (0, [w8, w11, w47, w31, w4, w72]), (0, [w8, w11, w47, w6, w30, w72]), (0, [w8, w11, w47, w2, w10, w72]), (0, [w47, w23, w24, w6, w4, w51]), (0, [w11, w47, w2, w23, w10, w51]), (0, [w8, w24, w74, w6, w4, w51]), (0, [w8, w11, w74, w31, w4, w51]), (0, [w8, w11, w74, w6, w30, w51]), (0, [w8, w11, w2, w74, w10, w51])], [], [], [(0, [w52, w11, w47, w2, w33, w17]), (0, [w52, w11, w47, w2, w17, w5])], [(0, [w11, w50, w79, w23, w10, w5]), (0, [w49, w50, w23, w24, w10, w5]), (0, [w49, w8, w24, w82, w10, w5]), (0, [w49, w8, w11, w82, w5, w32]), (0, [w49, w8, w11, w50, w26, w32])]],
   [[(0, [w49, w11, w23, w82, w10, w5]), (0, [w49, w11, w50, w23, w10, w26])], [(0, [w50, w79, w24, w3, w4, w5]), (0, [w11, w50, w79, w3, w30, w5]), (0, [w66, w1, w2, w3, w4, w48]), (0, [w11, w80, w2, w3, w4, w48]), (0, [w11, w1, w68, w3, w4, w48]), (0, [w11, w1, w2, w3, w4, w81]), (0, [w49, w50, w24, w3, w30, w5])], [(0, [w84, w1, w2, w6, w7, w13]), (0, [w49, w1, w2, w6, w7, w85]), (0, [w49, w80, w2, w6, w7, w13]), (0, [w49, w1, w68, w6, w7, w13])], [(0, [w84, w11, w1, w2, w17, w5]), (0, [w49, w66, w1, w2, w17, w5]), (0, [w49, w11, w80, w2, w17, w5]), (0, [w49, w11, w1, w68, w17, w5]), (0, [w49, w11, w1, w2, w17, w69]), (0, [w49, w11, w1, w2, w88, w17])], [(0, [w11, w22, w2, w10, w17, w5])], [(0, [w11, w53, w2, w3, w4, w5]), (0, [w56, w50, w2, w3, w4, w5]), (0, [w11, w50, w59, w3, w4, w5]), (0, [w11, w50, w2, w3, w4, w60])], [], [(0, [w49, w1, w50, w2, w17, w13])], [(0, [w8, w11, w22, w2, w10, w36]), (0, [w1, w37, w23, w6, w4, w13]), (0, [w35, w1, w2, w23, w10, w13]), (0, [w35, w8, w1, w31, w4, w40]), (0, [w35, w8, w1, w6, w30, w40]), (0, [w35, w8, w1, w2, w10, w40]), (0, [w35, w8, w39, w31, w4, w13]), (0, [w35, w8, w39, w6, w30, w13]), (0, [w35, w8, w2, w39, w10, w13]), (0, [w8, w11, w1, w2, w43, w10]), (0, [w35, w8, w1, w2, w10, w44]), (0, [w35, w8, w11, w2, w10, w45]), (0, [w35, w8, w11, w1, w10, w46]), (0, [w52, w1, w79, w23, w10, w13]), (0, [w49, w1, w73, w23, w10, w13]), (0, [w49, w52, w8, w1, w32, w40]), (0, [w49, w52, w8, w39, w32, w13])], [(0, [w11, w1, w37, w27, w4, w5]), (0, [w35, w1, w24, w27, w4, w5]), (0, [w35, w24, w39, w3, w4, w5]), (0, [w35, w11, w39, w3, w30, w5]), (0, [w35, w11, w1, w3, w30, w26]), (0, [w64, w1, w2, w3, w4, w65]), (0, [w11, w22, w2, w3, w4, w77])], [(0, [w11, w1, w2, w6, w17, w34]), (0, [w11, w22, w2, w6, w7, w71])], [(0, [w52, w11, w1, w2, w17, w63]), (0, [w52, w11, w50, w2, w17, w48]), (0, [w52, w1, w2, w17, w48, w13])], [(0, [w11, w47, w23, w6, w4, w72]), (0, [w11, w23, w74, w6, w4, w51]), (0, [w11, w47, w2, w3, w17, w51]), (0, [w11, w47, w2, w3, w10, w51])], [(0, [w62, w47, w2, w3, w4, w13]), (0, [w47, w2, w24, w3, w4, w51]), (0, [w11, w47, w2, w3, w30, w51])], [], []],
   [[], [(0, [w8, w11, w50, w2, w86, w10]), (0, [w49, w8, w50, w2, w10, w44]), (0, [w49, w8, w11, w2, w10, w87]), (0, [w49, w8, w11, w50, w10, w46])], [(0, [w11, w50, w79, w27, w4, w5]), (0, [w49, w50, w24, w27, w4, w5]), (0, [w49, w24, w82, w3, w4, w5]), (0, [w49, w11, w82, w3, w30, w5]), (0, [w49, w11, w50, w3, w30, w26])], [(0, [w11, w22, w2, w6, w7, w48])], [(0, [w52, w11, w47, w2, w17, w71])], [(0, [w11, w22, w2, w7, w17, w5]), (0, [w11, w22, w2, w7, w10, w5])], [(0, [w11, w22, w2, w3, w4, w13])], [(1, [w11, w22, w2, w17, w5])], [], [(0, [w35, w1, w23, w6, w4, w40]), (0, [w35, w23, w39, w6, w4, w13]), (0, [w35, w1, w2, w3, w17, w13]), (0, [w35, w1, w2, w3, w10, w13]), (0, [w35, w8, w39, w6, w4, w40]), (0, [w8, w1, w73, w24, w10, w48]), (0, [w8, w11, w1, w73, w48, w32]), (0, [w52, w8, w1, w24, w48, w32]), (0, [w49, w52, w1, w23, w10, w40]), (0, [w49, w52, w23, w39, w10, w13]), (0, [w49, w52, w8, w39, w10, w40])], [(0, [w1, w2, w37, w3, w4, w13]), (0, [w35, w11, w39, w27, w4, w5]), (0, [w35, w11, w1, w27, w4, w26]), (0, [w35, w1, w2, w3, w30, w13]), (0, [w35, w11, w39, w3, w4, w26]), (0, [w1, w79, w73, w3, w4, w13]), (0, [w52, w1, w79, w3, w30, w13]), (0, [w49, w1, w73, w3, w30, w13])], [(0, [w11, w1, w2, w6, w7, w29]), (0, [w1, w37, w24, w6, w7, w5]), (0, [w11, w1, w37, w31, w7, w5]), (0, [w35, w1, w24, w31, w7, w5]), (0, [w11, w1, w2, w6, w7, w34])], [], [(0, [w11, w47, w2, w3, w7, w51]), (0, [w8, w11, w47, w2, w17, w51])], [(0, [w55, w1, w2, w3, w4, w13]), (0, [w52, w1, w2, w3, w4, w57]), (0, [w52, w58, w2, w3, w4, w13]), (0, [w52, w1, w59, w3, w4, w13]), (0, [w11, w47, w2, w3, w4, w72]), (0, [w11, w47, w2, w27, w4, w51]), (0, [w11, w2, w74, w3, w4, w51])], []],
   [[(0, [w62, w47, w2, w6, w7, w13]), (0, [w47, w2, w24, w6, w7, w51]), (0, [w11, w47, w2, w31, w7, w51])], [(0, [w11, w62, w47, w2, w17, w5])], [(0, [w8, w50, w24, w31, w4, w48]), (0, [w8, w50, w24, w6, w30, w48]), (0, [w8, w50, w2, w24, w10, w48]), (0, [w8, w11, w50, w31, w30, w48]), (0, [w8, w11, w50, w2, w48, w32])], [(0, [w49, w11, w82, w27, w4, w5]), (0, [w49, w11, w50, w27, w4, w26])], [(0, [w50, w79, w24, w6, w7, w5]), (0, [w11, w50, w79, w31, w7, w5]), (0, [w66, w1, w2, w6, w7, w48]), (0, [w11, w80, w2, w6, w7, w48]), (0, [w11, w1, w68, w6, w7, w48]), (0, [w11, w1, w2, w6, w7, w81]), (0, [w49, w50, w24, w31, w7, w5])], [(0, [w49, w70, w1, w2, w17, w13])], [(0, [w8, w66, w47, w2, w10, w5]), (0, [w8, w11, w67, w2, w10, w5]), (0, [w8, w11, w47, w68, w10, w5]), (0, [w8, w11, w47, w2, w10, w69])], [], [(0, [w11, w53, w2, w6, w7, w5]), (0, [w56, w50, w2, w6, w7, w5]), (0, [w11, w50, w59, w6, w7, w5]), (0, [w11, w50, w2, w6, w7, w60])], [(0, [w49, w11, w1, w2, w17, w34]), (0, [w11, w1, w50, w2, w17, w48])], [(0, [w8, w11, w1, w2, w10, w21]), (0, [w8, w1, w22, w2, w10, w13]), (0, [w8, w1, w2, w10, w34, w13]), (0, [w35, w1, w2, w3, w7, w13]), (0, [w35, w8, w1, w2, w17, w13]), (0, [w8, w11, w50, w2, w10, w34]), (0, [w8, w47, w50, w2, w10, w13]), (0, [w52, w8, w11, w1, w78, w32]), (0, [w8, w11, w50, w2, w10, w29]), (0, [w11, w1, w73, w23, w10, w48]), (0, [w52, w1, w23, w24, w10, w48]), (0, [w52, w8, w24, w39, w10, w48]), (0, [w52, w8, w11, w39, w48, w32])], [(0, [w11, w22, w2, w3, w4, w36]), (0, [w35, w1, w2, w27, w4, w13]), (0, [w35, w1, w2, w3, w4, w40]), (0, [w35, w2, w39, w3, w4, w13]), (0, [w52, w1, w79, w27, w4, w13]), (0, [w49, w1, w73, w27, w4, w13]), (0, [w49, w52, w1, w3, w30, w40]), (0, [w49, w52, w39, w3, w30, w13])], [(0, [w11, w1, w37, w6, w28, w5]), (0, [w35, w1, w24, w6, w28, w5]), (0, [w35, w24, w39, w6, w7, w5]), (0, [w35, w11, w39, w31, w7, w5]), (0, [w35, w11, w1, w31, w7, w26]), (0, [w64, w1, w2, w6, w7, w65]), (0, [w11, w22, w2, w6, w7, w77])], [(0, [w11, w64, w1, w2, w17, w51]), (0, [w52, w11, w47, w2, w17, w48])], [], []]]
def c5_2 : List (List (List Entry)) :=
  [[[], [(0, [w55, w1, w2, w6, w7, w13]), (0, [w52, w1, w2, w6, w7, w57]), (0, [w52, w58, w2, w6, w7, w13]), (0, [w52, w1, w59, w6, w7, w13]), (0, [w11, w47, w2, w6, w7, w72]), (0, [w11, w47, w2, w6, w28, w51]), (0, [w11, w2, w74, w6, w7, w51])], [(0, [w55, w11, w1, w2, w17, w5]), (0, [w52, w56, w1, w2, w17, w5]), (0, [w52, w11, w58, w2, w17, w5]), (0, [w52, w11, w1, w59, w17, w5]), (0, [w52, w11, w1, w2, w17, w60]), (0, [w52, w11, w1, w2, w83, w17])], [(0, [w8, w11, w50, w31, w4, w78]), (0, [w8, w11, w50, w6, w30, w78]), (0, [w8, w11, w50, w2, w10, w78]), (0, [w50, w23, w24, w6, w4, w48]), (0, [w11, w50, w2, w23, w10, w48]), (0, [w8, w24, w82, w6, w4, w48]), (0, [w8, w11, w82, w31, w4, w48]), (0, [w8, w11, w82, w6, w30, w48]), (0, [w8, w11, w2, w82, w10, w48])], [], [(0, [w11, w50, w79, w6, w28, w5]), (0, [w49, w50, w24, w6, w28, w5]), (0, [w49, w24, w82, w6, w7, w5]), (0, [w49, w11, w82, w31, w7, w5]), (0, [w49, w11, w50, w31, w7, w26])], [(0, [w35, w11, w1, w2, w17, w51]), (0, [w11, w1, w2, w17, w51, w34])], [], [(0, [w11, w22, w2, w4, w17, w5])], [(0, [w11, w22, w2, w6, w7, w13])], [], [(0, [w11, w1, w2, w10, w17, w34]), (0, [w52, w11, w1, w23, w10, w78]), (0, [w52, w11, w23, w39, w10, w48])], [(0, [w1, w73, w24, w3, w4, w48]), (0, [w11, w1, w73, w3, w30, w48]), (0, [w52, w1, w24, w3, w30, w48]), (0, [w49, w52, w1, w27, w4, w40]), (0, [w49, w52, w39, w27, w4, w13]), (0, [w49, w52, w39, w3, w4, w40])], [(0, [w1, w2, w37, w6, w7, w13]), (0, [w35, w11, w39, w6, w28, w5]), (0, [w35, w11, w1, w6, w28, w26]), (0, [w35, w1, w2, w31, w7, w13]), (0, [w35, w11, w39, w6, w7, w26]), (0, [w1, w79, w73, w6, w7, w13]), (0, [w52, w1, w79, w31, w7, w13]), (0, [w49, w1, w73, w31, w7, w13])], [(0, [w35, w11, w22, w2, w17, w5]), (0, [w11, w1, w2, w37, w17, w5]), (0, [w35, w1, w2, w24, w17, w5]), (0, [w35, w8, w11, w1, w2, w42]), (0, [w11, w1, w79, w73, w17, w5]), (0, [w52, w1, w79, w24, w17, w5]), (0, [w49, w1, w73, w24, w17, w5]), (0, [w49, w52, w8, w11, w1, w89])], []],
   [[], [], [(0, [w11, w47, w2, w6, w17, w51])], [(0, [w52, w11, w22, w2, w17, w5]), (0, [w52, w11, w47, w2, w17, w13])], [(0, [w11, w50, w23, w6, w4, w78]), (0, [w11, w23, w82, w6, w4, w48]), (0, [w11, w50, w2, w3, w17, w48]), (0, [w11, w50, w2, w3, w10, w48])], [(0, [w50, w2, w24, w3, w4, w48]), (0, [w11, w50, w2, w3, w30, w48])], [(0, [w49, w11, w82, w6, w28, w5]), (0, [w49, w11, w50, w6, w28, w26])], [(0, [w11, w50, w2, w79, w17, w5]), (0, [w70, w11, w1, w2, w17, w48]), (0, [w49, w50, w2, w24, w17, w5]), (0, [w49, w8, w11, w50, w2, w42])], [], [(0, [w66, w47, w2, w3, w4, w5]), (0, [w11, w67, w2, w3, w4, w5]), (0, [w11, w47, w68, w3, w4, w5]), (0, [w11, w47, w2, w3, w4, w69])], [], [(0, [w11, w1, w18, w6, w4, w5]), (0, [w19, w11, w1, w2, w10, w5]), (0, [w61, w11, w50, w2, w17, w5])], [(0, [w11, w1, w2, w7, w17, w34]), (0, [w11, w1, w2, w7, w10, w34]), (0, [w8, w11, w47, w2, w10, w34]), (0, [w8, w11, w47, w2, w10, w29]), (0, [w8, w11, w50, w2, w10, w71])], [(0, [w11, w1, w2, w3, w4, w21]), (0, [w1, w22, w2, w3, w4, w13]), (0, [w1, w2, w3, w4, w34, w13]), (0, [w11, w50, w2, w3, w4, w34]), (0, [w47, w50, w2, w3, w4, w13]), (0, [w52, w11, w1, w3, w30, w78]), (0, [w11, w50, w2, w3, w4, w29]), (0, [w11, w1, w73, w27, w4, w48]), (0, [w52, w1, w24, w27, w4, w48]), (0, [w52, w24, w39, w3, w4, w48]), (0, [w52, w11, w39, w3, w30, w48])], [(0, [w11, w22, w2, w6, w7, w36]), (1, [w11, w1, w2, w17, w34]), (0, [w35, w1, w2, w6, w28, w13]), (0, [w35, w1, w2, w6, w7, w40]), (0, [w35, w2, w39, w6, w7, w13]), (0, [w52, w1, w79, w6, w28, w13]), (0, [w49, w1, w73, w6, w28, w13]), (0, [w49, w52, w1, w31, w7, w40]), (0, [w49, w52, w39, w31, w7, w13])], [(0, [w35, w11, w1, w2, w5, w41]), (0, [w35, w11, w2, w39, w17, w5]), (0, [w35, w11, w1, w2, w17, w26]), (0, [w52, w11, w1, w79, w5, w41]), (0, [w49, w11, w1, w2, w17, w65]), (0, [w49, w11, w50, w2, w17, w51]), (0, [w49, w11, w1, w73, w5, w41]), (0, [w49, w1, w2, w17, w51, w13]), (0, [w49, w52, w1, w24, w5, w41]), (0, [w49, w52, w24, w39, w17, w5])]],
   [[(0, [w52, w1, w2, w79, w17, w13]), (0, [w49, w1, w2, w73, w17, w13]), (0, [w49, w52, w11, w39, w5, w41]), (0, [w49, w52, w11, w1, w26, w41]), (0, [w52, w1, w2, w17, w13, w63]), (0, [w49, w52, w11, w39, w17, w26])], [(0, [w8, w11, w1, w2, w10, w54]), (0, [w8, w56, w1, w2, w10, w51]), (0, [w8, w11, w58, w2, w10, w51]), (0, [w8, w11, w1, w59, w10, w51]), (0, [w8, w47, w73, w24, w10, w5]), (0, [w8, w11, w47, w73, w5, w32]), (0, [w52, w8, w47, w24, w5, w32])], [], [], [(0, [w61, w52, w1, w2, w17, w13])], [(0, [w11, w50, w2, w3, w7, w48]), (0, [w8, w11, w50, w2, w17, w48])], [(0, [w11, w50, w2, w3, w4, w78]), (0, [w11, w50, w2, w27, w4, w48]), (0, [w11, w2, w82, w3, w4, w48])], [], [(0, [w52, w11, w47, w2, w17, w36]), (0, [w49, w11, w50, w2, w5, w41]), (0, [w49, w11, w2, w82, w17, w5]), (0, [w49, w11, w50, w2, w17, w26])], [], [], [], [], [(0, [w8, w20, w1, w2, w10, w13]), (0, [w8, w1, w79, w24, w10, w51]), (0, [w8, w11, w1, w79, w51, w32]), (0, [w49, w8, w1, w24, w51, w32])], [(0, [w52, w11, w1, w27, w4, w78]), (0, [w52, w11, w39, w27, w4, w48])], [(0, [w35, w1, w2, w6, w17, w13]), (0, [w1, w73, w24, w6, w7, w48]), (0, [w11, w1, w73, w31, w7, w48]), (0, [w52, w1, w24, w31, w7, w48]), (0, [w49, w52, w1, w6, w28, w40]), (0, [w49, w52, w39, w6, w28, w13]), (0, [w49, w52, w39, w6, w7, w40])]]]
def c5_3 : List (List (List Entry)) :=
  [[[(0, [w11, w1, w2, w6, w7, w21]), (0, [w1, w22, w2, w6, w7, w13]), (0, [w1, w2, w6, w7, w34, w13]), (0, [w11, w50, w2, w6, w7, w34]), (0, [w47, w50, w2, w6, w7, w13]), (0, [w52, w11, w1, w31, w7, w78]), (0, [w11, w50, w2, w6, w7, w29]), (0, [w11, w1, w73, w6, w28, w48]), (0, [w52, w1, w24, w6, w28, w48]), (0, [w52, w24, w39, w6, w7, w48]), (0, [w52, w11, w39, w31, w7, w48])], [(0, [w11, w1, w22, w2, w17, w5]), (0, [w11, w1, w2, w17, w5, w34]), (0, [w35, w11, w1, w2, w33, w17]), (0, [w35, w11, w1, w2, w17, w5]), (0, [w49, w11, w47, w2, w17, w51]), (0, [w11, w47, w50, w2, w17, w5]), (0, [w11, w1, w2, w17, w48, w51]), (0, [w49, w52, w1, w2, w41, w13]), (0, [w49, w52, w1, w2, w17, w40]), (0, [w49, w52, w2, w39, w17, w13]), (0, [w52, w11, w1, w2, w86, w17]), (0, [w49, w11, w1, w2, w75, w17]), (0, [w49, w52, w1, w2, w17, w44]), (0, [w49, w52, w11, w2, w17, w45]), (0, [w49, w52, w11, w1, w17, w46])], [(0, [w8, w11, w22, w2, w10, w51]), (0, [w8, w11, w47, w2, w10, w65]), (0, [w11, w47, w73, w23, w10, w5]), (0, [w52, w47, w23, w24, w10, w5]), (0, [w52, w8, w24, w74, w10, w5]), (0, [w52, w8, w11, w74, w5, w32]), (0, [w52, w8, w11, w47, w26, w32])], [], [], [(0, [w35, w11, w1, w2, w17, w34])], [(0, [w8, w64, w50, w2, w10, w13])], [], [(0, [w50, w2, w24, w6, w7, w48]), (0, [w11, w50, w2, w31, w7, w48])], [], [(0, [w8, w0, w1, w2, w10, w5]), (0, [w8, w11, w12, w2, w10, w5]), (0, [w8, w11, w1, w14, w10, w5]), (0, [w8, w11, w1, w2, w10, w15]), (0, [w8, w22, w24, w31, w4, w5]), (0, [w8, w22, w24, w6, w30, w5]), (0, [w8, w22, w2, w24, w10, w5]), (0, [w8, w11, w22, w31, w30, w5]), (0, [w8, w11, w22, w2, w5, w32])], [], [(0, [w66, w47, w2, w6, w7, w5]), (0, [w11, w67, w2, w6, w7, w5]), (0, [w11, w47, w68, w6, w7, w5]), (0, [w11, w47, w2, w6, w7, w69])], [(0, [w19, w1, w2, w6, w4, w13]), (0, [w49, w11, w1, w2, w17, w77])], [(0, [w11, w1, w79, w23, w10, w51]), (0, [w49, w8, w11, w1, w72, w32]), (0, [w49, w1, w23, w24, w10, w51]), (0, [w49, w8, w24, w39, w10, w51]), (0, [w49, w8, w11, w39, w51, w32])], [(0, [w11, w1, w2, w4, w17, w34]), (0, [w11, w47, w2, w3, w4, w34]), (0, [w11, w47, w2, w3, w4, w29]), (0, [w11, w50, w2, w3, w4, w71])]],
   [[(0, [w20, w1, w2, w3, w4, w13]), (0, [w1, w79, w24, w3, w4, w51]), (0, [w11, w1, w79, w3, w30, w51]), (0, [w49, w1, w24, w3, w30, w51])], [(0, [w52, w11, w1, w6, w28, w78]), (0, [w52, w11, w39, w6, w28, w48])], [(0, [w11, w1, w2, w73, w17, w48]), (0, [w52, w1, w2, w24, w17, w48])], [(0, [w11, w47, w2, w10, w17, w51]), (0, [w52, w11, w23, w74, w10, w5]), (0, [w52, w11, w47, w23, w10, w26])], [(0, [w11, w1, w2, w3, w4, w54]), (0, [w56, w1, w2, w3, w4, w51]), (0, [w11, w58, w2, w3, w4, w51]), (0, [w11, w1, w59, w3, w4, w51]), (0, [w47, w73, w24, w3, w4, w5]), (0, [w11, w47, w73, w3, w30, w5]), (0, [w52, w47, w24, w3, w30, w5])], [], [], [], [], [(0, [w11, w50, w2, w6, w7, w78]), (0, [w11, w50, w2, w6, w28, w48]), (0, [w11, w2, w82, w6, w7, w48])], [(0, [w52, w11, w1, w2, w17, w34]), (0, [w52, w1, w47, w2, w17, w13]), (0, [w49, w11, w50, w2, w33, w17]), (0, [w49, w11, w50, w2, w17, w5])], [(0, [w22, w23, w24, w6, w4, w5]), (0, [w11, w22, w2, w23, w10, w5]), (0, [w8, w24, w25, w6, w4, w5]), (0, [w8, w11, w25, w31, w4, w5]), (0, [w8, w11, w25, w6, w30, w5]), (0, [w8, w11, w2, w25, w10, w5]), (0, [w8, w11, w22, w31, w4, w26]), (0, [w8, w11, w22, w6, w30, w26]), (0, [w8, w11, w22, w2, w10, w26])], [], [], [(0, [w49, w35, w1, w2, w17, w13])], [(0, [w8, w1, w2, w10, w13, w21]), (0, [w49, w11, w1, w23, w10, w72]), (0, [w49, w11, w23, w39, w10, w51]), (0, [w8, w1, w2, w10, w63, w65])]],
   [[(0, [w35, w1, w2, w10, w17, w13]), (0, [w8, w11, w47, w2, w10, w77])], [(0, [w11, w1, w79, w27, w4, w51]), (0, [w49, w11, w1, w3, w30, w72]), (0, [w49, w1, w24, w27, w4, w51]), (0, [w49, w24, w39, w3, w4, w51]), (0, [w49, w11, w39, w3, w30, w51])], [(0, [w11, w47, w2, w6, w7, w34]), (0, [w11, w47, w2, w6, w7, w29]), (0, [w11, w50, w2, w6, w7, w71])], [(0, [w52, w11, w1, w2, w17, w78]), (0, [w52, w11, w1, w2, w48, w41]), (0, [w52, w11, w2, w39, w17, w48]), (0, [w49, w52, w1, w2, w17, w13])], [(0, [w11, w47, w2, w7, w17, w51]), (0, [w11, w47, w2, w7, w10, w51]), (0, [w8, w11, w47, w2, w75, w10]), (0, [w52, w8, w47, w2, w10, w44]), (0, [w52, w8, w11, w2, w10, w76]), (0, [w52, w8, w11, w47, w10, w46])], [(0, [w11, w22, w2, w3, w4, w51]), (0, [w11, w47, w2, w3, w4, w65]), (0, [w11, w47, w73, w27, w4, w5]), (0, [w52, w47, w24, w27, w4, w5]), (0, [w52, w24, w74, w3, w4, w5]), (0, [w52, w11, w74, w3, w30, w5]), (0, [w52, w11, w47, w3, w30, w26])], [(1, [w11, w47, w2, w17, w51])], [], [], [(0, [w64, w50, w2, w3, w4, w13])], [(0, [w11, w50, w2, w6, w17, w48])], [], [(0, [w8, w1, w2, w6, w4, w9]), (0, [w8, w12, w2, w6, w4, w13]), (0, [w8, w1, w14, w6, w4, w13]), (0, [w16, w8, w1, w2, w10, w13]), (0, [w11, w23, w25, w6, w4, w5]), (0, [w11, w22, w23, w6, w4, w26]), (0, [w11, w22, w2, w3, w17, w5]), (0, [w11, w22, w2, w3, w10, w5])], [(0, [w0, w1, w2, w3, w4, w5]), (0, [w11, w12, w2, w3, w4, w5]), (0, [w11, w1, w14, w3, w4, w5]), (0, [w11, w1, w2, w3, w4, w15]), (0, [w22, w2, w24, w3, w4, w5]), (0, [w11, w22, w2, w3, w30, w5])], [], [(0, [w70, w11, w47, w2, w17, w5])]]]
def T5 : Tab := (15, 16, c5_0 ++ c5_1 ++ c5_2 ++ c5_3)
def c6_0 : List (List (List Entry)) :=
  [[[(0, [w52, w11, w47, w2, w6, w7, w51]), (0, [w49, w11, w50, w2, w6, w7, w77])], [(0, [w8, w11, w1, w2, w6, w10, w34]), (0, [w49, w52, w11, w1, w2, w17, w48])], [(0, [w8, w11, w22, w2, w6, w4, w29]), (0, [w8, w11, w22, w2, w6, w4, w34]), (0, [w8, w1, w2, w24, w6, w4, w34]), (0, [w8, w11, w1, w2, w31, w4, w34]), (0, [w8, w11, w1, w2, w6, w30, w34]), (0, [w35, w1, w2, w6, w4, w7, w13]), (0, [w8, w62, w1, w2, w6, w4, w63]), (0, [w52, w8, w11, w1, w2, w10, w63]), (0, [w52, w8, w11, w50, w2, w10, w48]), (0, [w52, w8, w1, w2, w10, w48, w13]), (0, [w49, w52, w1, w2, w7, w17, w13]), (0, [w49, w52, w1, w2, w7, w10, w13])], [(0, [w35, w11, w1, w2, w4, w17, w5]), (0, [w35, w11, w47, w2, w3, w4, w5]), (0, [w11, w47, w22, w2, w3, w4, w5]), (0, [w11, w62, w1, w2, w3, w4, w48])], [(0, [w35, w11, w1, w2, w6, w7, w13]), (0, [w35, w1, w2, w6, w7, w5, w13]), (0, [w35, w11, w50, w2, w6, w7, w5]), (0, [w52, w64, w1, w2, w6, w7, w13]), (0, [w11, w1, w2, w79, w6, w7, w51]), (0, [w49, w62, w1, w2, w6, w7, w13]), (0, [w11, w50, w22, w2, w6, w7, w5]), (0, [w49, w1, w2, w24, w6, w7, w51]), (0, [w49, w11, w1, w2, w31, w7, w51]), (1, [w49, w52, w1, w2, w17, w13])], [(0, [w52, w11, w64, w1, w2, w17, w5]), (0, [w49, w11, w62, w1, w2, w17, w5])], [], [], [(0, [w61, w11, w1, w2, w6, w7, w51]), (0, [w11, w47, w2, w73, w6, w7, w5]), (0, [w52, w47, w2, w24, w6, w7, w5]), (0, [w52, w11, w47, w2, w31, w7, w5])], [], [(0, [w84, w8, w11, w1, w2, w10, w5]), (0, [w49, w8, w66, w1, w2, w10, w5]), (0, [w49, w8, w11, w80, w2, w10, w5]), (0, [w49, w8, w11, w1, w68, w10, w5]), (0, [w49, w8, w11, w1, w2, w10, w69])], [(0, [w11, w1, w47, w2, w3, w4, w51])], [], [], [(0, [w8, w11, w22, w2, w6, w4, w5]), (0, [w49, w8, w1, w50, w2, w10, w13])], [(0, [w49, w11, w50, w2, w3, w4, w36])]],
   [[], [(0, [w16, w11, w1, w2, w6, w7, w5])], [(0, [w8, w11, w1, w2, w6, w7, w34])], [(0, [w8, w11, w1, w2, w6, w4, w38]), (0, [w11, w1, w2, w23, w6, w4, w34]), (0, [w8, w11, w2, w39, w6, w4, w34]), (0, [w52, w11, w1, w2, w10, w17, w48])], [], [(0, [w49, w11, w1, w2, w6, w7, w72]), (0, [w49, w11, w1, w2, w6, w28, w51]), (0, [w49, w11, w2, w39, w6, w7, w51])], [], [], [], [(0, [w35, w11, w1, w2, w6, w7, w36]), (0, [w52, w11, w47, w2, w6, w28, w5]), (0, [w52, w11, w2, w74, w6, w7, w5]), (0, [w52, w11, w47, w2, w6, w7, w26])], [], [(0, [w8, w11, w50, w2, w6, w4, w63]), (0, [w52, w8, w11, w47, w2, w10, w71])], [(0, [w49, w11, w22, w2, w3, w4, w5]), (1, [w11, w50, w2, w6, w7, w48]), (0, [w11, w50, w2, w3, w4, w5, w48]), (0, [w49, w11, w50, w2, w4, w17, w5])], [(0, [w52, w35, w1, w2, w6, w7, w13]), (0, [w49, w11, w50, w2, w6, w7, w13])], [(1, [w8, w11, w22, w2, w10, w5]), (0, [w52, w35, w11, w1, w2, w17, w5])], []],
   [[(0, [w49, w8, w11, w1, w2, w10, w34]), (0, [w8, w11, w1, w50, w2, w10, w48])], [(0, [w49, w1, w50, w2, w3, w4, w13])], [(0, [w49, w11, w50, w2, w6, w7, w36])], [], [(0, [w11, w1, w2, w6, w3, w4, w34]), (0, [w8, w11, w64, w1, w2, w10, w51]), (0, [w8, w11, w22, w2, w6, w4, w71]), (0, [w52, w8, w11, w47, w2, w10, w48]), (0, [w52, w11, w1, w2, w7, w17, w48]), (0, [w52, w11, w1, w2, w7, w10, w48])], [(0, [w52, w11, w1, w2, w3, w4, w63]), (0, [w52, w11, w50, w2, w3, w4, w48]), (0, [w52, w1, w2, w3, w4, w48, w13]), (0, [w49, w52, w1, w2, w4, w17, w13])], [(0, [w35, w11, w47, w2, w6, w7, w5]), (0, [w11, w47, w22, w2, w6, w7, w5]), (0, [w11, w62, w1, w2, w6, w7, w48]), (1, [w52, w11, w1, w2, w17, w48]), (0, [w49, w11, w1, w2, w6, w17, w51])], [(0, [w49, w52, w11, w50, w2, w17, w5]), (0, [w49, w52, w11, w1, w2, w17, w13]), (0, [w49, w52, w1, w2, w17, w5, w13])], [(0, [w8, w11, w62, w47, w2, w10, w5])], [], [(0, [w52, w11, w47, w2, w6, w17, w5])], [], [(0, [w84, w8, w1, w2, w6, w4, w13]), (0, [w49, w8, w1, w2, w6, w4, w85]), (0, [w49, w8, w80, w2, w6, w4, w13]), (0, [w49, w8, w1, w68, w6, w4, w13]), (0, [w49, w70, w8, w1, w2, w10, w13])], [(0, [w84, w11, w1, w2, w3, w4, w5]), (0, [w49, w66, w1, w2, w3, w4, w5]), (0, [w49, w11, w80, w2, w3, w4, w5]), (0, [w49, w11, w1, w68, w3, w4, w5]), (0, [w49, w11, w1, w2, w3, w4, w69])], [(0, [w11, w1, w47, w2, w6, w7, w51])], []],
   [[], [(1, [w11, w22, w2, w3, w4, w5])], [], [], [], [(0, [w35, w8, w11, w22, w2, w10, w5]), (0, [w8, w11, w1, w2, w6, w4, w29]), (0, [w8, w1, w37, w24, w6, w4, w5]), (0, [w8, w11, w1, w37, w31, w4, w5]), (0, [w8, w11, w1, w37, w6, w30, w5]), (0, [w8, w11, w1, w2, w37, w10, w5]), (0, [w35, w8, w1, w24, w31, w4, w5]), (0, [w35, w8, w1, w24, w6, w30, w5]), (0, [w35, w8, w1, w2, w24, w10, w5]), (0, [w35, w8, w11, w1, w31, w30, w5]), (0, [w35, w8, w11, w1, w2, w5, w32]), (0, [w8, w11, w1, w2, w6, w4, w34]), (0, [w8, w11, w1, w79, w73, w10, w5]), (0, [w52, w8, w1, w79, w24, w10, w5]), (0, [w52, w8, w11, w1, w79, w5, w32]), (0, [w49, w8, w1, w73, w24, w10, w5]), (0, [w49, w8, w11, w1, w73, w5, w32]), (0, [w49, w52, w8, w1, w24, w5, w32])], [], [(0, [w8, w11, w47, w2, w3, w4, w51])], [], [(0, [w55, w8, w11, w1, w2, w10, w5]), (0, [w52, w8, w56, w1, w2, w10, w5]), (0, [w52, w8, w11, w58, w2, w10, w5]), (0, [w52, w8, w11, w1, w59, w10, w5]), (0, [w52, w8, w11, w1, w2, w10, w60])], [], [], [(0, [w49, w52, w11, w1, w2, w17, w36])], [(0, [w8, w11, w22, w2, w6, w4, w48]), (0, [w35, w8, w11, w1, w2, w10, w51]), (0, [w11, w50, w2, w6, w4, w7, w48]), (0, [w8, w11, w1, w2, w10, w51, w34])], [(0, [w52, w11, w47, w2, w3, w4, w71])], [(0, [w8, w11, w22, w2, w4, w10, w5]), (0, [w49, w11, w22, w2, w6, w7, w5]), (0, [w11, w50, w2, w6, w7, w5, w48])]],
   [[(0, [w84, w11, w1, w2, w6, w7, w5]), (0, [w49, w66, w1, w2, w6, w7, w5]), (0, [w49, w11, w80, w2, w6, w7, w5]), (0, [w49, w11, w1, w68, w6, w7, w5]), (0, [w49, w11, w1, w2, w6, w7, w69])], [], [(0, [w8, w11, w53, w2, w6, w4, w5]), (0, [w8, w56, w50, w2, w6, w4, w5]), (0, [w8, w11, w50, w59, w6, w4, w5]), (0, [w8, w11, w50, w2, w6, w4, w60]), (0, [w61, w8, w11, w50, w2, w10, w5])], [(0, [w49, w11, w1, w2, w3, w4, w34]), (0, [w11, w1, w50, w2, w3, w4, w48])], [(0, [w35, w8, w1, w2, w3, w4, w13]), (0, [w49, w1, w50, w2, w6, w7, w13])], [(1, [w8, w11, w1, w2, w10, w34]), (0, [w49, w11, w1, w50, w2, w17, w5])], [(0, [w11, w1, w37, w23, w6, w4, w5]), (0, [w35, w1, w23, w24, w6, w4, w5]), (0, [w35, w11, w1, w2, w23, w10, w5]), (0, [w35, w8, w24, w39, w6, w4, w5]), (0, [w35, w8, w11, w39, w31, w4, w5]), (0, [w35, w8, w11, w39, w6, w30, w5]), (0, [w35, w8, w11, w2, w39, w10, w5]), (0, [w35, w8, w11, w1, w31, w4, w26]), (0, [w35, w8, w11, w1, w6, w30, w26]), (0, [w35, w8, w11, w1, w2, w10, w26]), (0, [w8, w64, w1, w2, w6, w4, w65]), (0, [w52, w11, w1, w79, w23, w10, w5]), (0, [w49, w8, w11, w1, w2, w10, w65]), (0, [w8, w11, w22, w2, w6, w4, w77]), (0, [w49, w8, w11, w50, w2, w10, w51]), (0, [w49, w11, w1, w73, w23, w10, w5]), (0, [w49, w8, w1, w2, w10, w51, w13]), (0, [w49, w52, w1, w23, w24, w10, w5]), (0, [w49, w52, w8, w24, w39, w10, w5]), (0, [w49, w52, w8, w11, w39, w5, w32]), (0, [w49, w52, w8, w11, w1, w26, w32])], [(0, [w11, w64, w1, w2, w3, w4, w51]), (0, [w52, w11, w47, w2, w3, w4, w48]), (0, [w52, w11, w1, w2, w4, w17, w48])], [(0, [w52, w11, w1, w2, w6, w7, w63]), (0, [w52, w11, w50, w2, w6, w7, w48]), (0, [w52, w1, w2, w6, w7, w48, w13])], [(0, [w8, w11, w47, w2, w6, w10, w51]), (0, [w49, w52, w11, w47, w2, w17, w5]), (0, [w52, w11, w1, w2, w17, w5, w48])], [(0, [w52, w8, w11, w22, w2, w10, w5]), (0, [w8, w62, w47, w2, w6, w4, w13]), (0, [w8, w47, w2, w24, w6, w4, w51]), (0, [w8, w11, w47, w2, w31, w4, w51]), (0, [w8, w11, w47, w2, w6, w30, w51]), (0, [w52, w8, w11, w47, w2, w10, w13])], [(0, [w11, w62, w47, w2, w3, w4, w5])], [], [], [(0, [w8, w50, w79, w24, w6, w4, w5]), (0, [w8, w11, w50, w79, w31, w4, w5]), (0, [w8, w11, w50, w79, w6, w30, w5]), (0, [w8, w11, w50, w2, w79, w10, w5]), (0, [w8, w66, w1, w2, w6, w4, w48]), (0, [w8, w11, w80, w2, w6, w4, w48]), (0, [w8, w11, w1, w68, w6, w4, w48]), (0, [w8, w11, w1, w2, w6, w4, w81]), (0, [w70, w8, w11, w1, w2, w10, w48]), (0, [w49, w8, w50, w24, w31, w4, w5]), (0, [w49, w8, w50, w24, w6, w30, w5]), (0, [w49, w8, w50, w2, w24, w10, w5]), (0, [w49, w8, w11, w50, w31, w30, w5]), (0, [w49, w8, w11, w50, w2, w5, w32])], [(0, [w49, w70, w1, w2, w3, w4, w13])]],
   [[(0, [w35, w11, w1, w2, w3, w4, w51]), (0, [w11, w1, w2, w3, w4, w51, w34])], [(0, [w52, w11, w47, w2, w6, w7, w71])], [], [(0, [w8, w11, w22, w2, w6, w4, w13])], [(1, [w11, w22, w2, w6, w7, w5])], [], [(0, [w35, w8, w1, w2, w6, w10, w13])], [(0, [w8, w1, w2, w37, w6, w4, w13]), (0, [w35, w11, w23, w39, w6, w4, w5]), (0, [w35, w11, w1, w23, w6, w4, w26]), (0, [w35, w11, w1, w2, w3, w17, w5]), (0, [w35, w11, w1, w2, w3, w10, w5]), (0, [w35, w8, w1, w2, w31, w4, w13]), (0, [w35, w8, w1, w2, w6, w30, w13]), (0, [w35, w8, w11, w39, w6, w4, w26]), (0, [w8, w1, w79, w73, w6, w4, w13]), (0, [w52, w8, w1, w79, w31, w4, w13]), (0, [w52, w8, w1, w79, w6, w30, w13]), (0, [w52, w8, w1, w2, w79, w10, w13]), (0, [w49, w8, w1, w73, w31, w4, w13]), (0, [w49, w8, w1, w73, w6, w30, w13]), (0, [w49, w8, w1, w2, w73, w10, w13]), (0, [w49, w11, w1, w2, w10, w17, w51]), (0, [w49, w52, w11, w23, w39, w10, w5]), (0, [w49, w52, w11, w1, w23, w10, w26]), (0, [w52, w8, w1, w2, w10, w13, w63]), (0, [w49, w52, w8, w1, w31, w30, w13]), (0, [w49, w52, w8, w1, w2, w32, w13]), (0, [w49, w52, w8, w11, w39, w10, w26])], [(0, [w35, w11, w22, w2, w3, w4, w5]), (0, [w11, w1, w2, w37, w3, w4, w5]), (0, [w35, w1, w2, w24, w3, w4, w5]), (0, [w35, w11, w1, w2, w3, w30, w5]), (0, [w11, w1, w79, w73, w3, w4, w5]), (0, [w52, w1, w79, w24, w3, w4, w5]), (0, [w52, w11, w1, w79, w3, w30, w5]), (0, [w49, w1, w73, w24, w3, w4, w5]), (0, [w49, w11, w1, w73, w3, w30, w5]), (0, [w49, w52, w1, w24, w3, w30, w5])], [], [(0, [w8, w11, w47, w2, w6, w7, w51])], [(0, [w55, w8, w1, w2, w6, w4, w13]), (0, [w52, w8, w1, w2, w6, w4, w57]), (0, [w52, w8, w58, w2, w6, w4, w13]), (0, [w52, w8, w1, w59, w6, w4, w13]), (0, [w61, w52, w8, w1, w2, w10, w13]), (0, [w8, w11, w47, w2, w6, w4, w72]), (0, [w11, w47, w2, w23, w6, w4, w51]), (0, [w8, w11, w2, w74, w6, w4, w51]), (0, [w52, w11, w47, w2, w10, w17, w5])], [(0, [w55, w11, w1, w2, w3, w4, w5]), (0, [w52, w56, w1, w2, w3, w4, w5]), (0, [w52, w11, w58, w2, w3, w4, w5]), (0, [w52, w11, w1, w59, w3, w4, w5]), (0, [w52, w11, w1, w2, w3, w4, w60])], [], [], [(0, [w52, w8, w11, w47, w2, w10, w36]), (0, [w11, w50, w79, w23, w6, w4, w5]), (0, [w49, w50, w23, w24, w6, w4, w5]), (0, [w49, w11, w50, w2, w23, w10, w5]), (0, [w49, w8, w24, w82, w6, w4, w5]), (0, [w49, w8, w11, w82, w31, w4, w5]), (0, [w49, w8, w11, w82, w6, w30, w5]), (0, [w49, w8, w11, w2, w82, w10, w5]), (0, [w49, w8, w11, w50, w31, w4, w26]), (0, [w49, w8, w11, w50, w6, w30, w26]), (0, [w49, w8, w11, w50, w2, w10, w26])]],
   [[(0, [w49, w11, w23, w82, w6, w4, w5]), (0, [w49, w11, w50, w23, w6, w4, w26]), (0, [w49, w11, w50, w2, w3, w17, w5]), (0, [w49, w11, w50, w2, w3, w10, w5])], [(0, [w11, w50, w2, w79, w3, w4, w5]), (0, [w70, w11, w1, w2, w3, w4, w48]), (0, [w49, w50, w2, w24, w3, w4, w5]), (0, [w49, w11, w50, w2, w3, w30, w5])], [(0, [w49, w70, w1, w2, w6, w7, w13])], [(0, [w49, w70, w11, w1, w2, w17, w5])], [(0, [w49, w8, w11, w1, w2, w10, w77])], [(0, [w61, w11, w50, w2, w3, w4, w5])], [(0, [w8, w11, w1, w2, w4, w10, w34]), (0, [w49, w11, w1, w2, w6, w7, w34]), (0, [w11, w1, w50, w2, w6, w7, w48])], [(0, [w35, w8, w1, w2, w6, w7, w13])], [(0, [w8, w11, w22, w2, w6, w4, w36]), (0, [w8, w11, w1, w22, w2, w10, w5]), (1, [w11, w1, w2, w3, w4, w34]), (0, [w8, w11, w1, w2, w10, w5, w34]), (0, [w35, w1, w2, w23, w6, w4, w13]), (0, [w35, w11, w1, w2, w3, w7, w5]), (0, [w35, w8, w11, w1, w2, w17, w5]), (0, [w35, w8, w1, w2, w6, w4, w40]), (0, [w35, w8, w2, w39, w6, w4, w13]), (0, [w35, w8, w11, w1, w2, w33, w10]), (0, [w49, w8, w11, w47, w2, w10, w51]), (0, [w8, w11, w47, w50, w2, w10, w5]), (0, [w52, w1, w79, w23, w6, w4, w13]), (0, [w8, w11, w1, w2, w10, w48, w51]), (0, [w49, w1, w73, w23, w6, w4, w13]), (0, [w49, w11, w1, w2, w7, w17, w51]), (0, [w49, w11, w1, w2, w7, w10, w51]), (0, [w49, w52, w1, w2, w23, w10, w13]), (0, [w49, w52, w8, w1, w31, w4, w40]), (0, [w49, w52, w8, w1, w6, w30, w40]), (0, [w49, w52, w8, w1, w2, w10, w40]), (0, [w49, w52, w8, w39, w31, w4, w13]), (0, [w49, w52, w8, w39, w6, w30, w13]), (0, [w49, w52, w8, w2, w39, w10, w13]), (0, [w52, w8, w11, w1, w2, w86, w10]), (0, [w49, w8, w11, w1, w2, w75, w10]), (0, [w49, w52, w8, w1, w2, w10, w44]), (0, [w49, w52, w8, w11, w2, w10, w45]), (0, [w49, w52, w8, w11, w1, w10, w46])], [(0, [w35, w11, w1, w2, w27, w4, w5]), (0, [w35, w11, w2, w39, w3, w4, w5]), (0, [w35, w11, w1, w2, w3, w4, w26]), (0, [w52, w11, w1, w79, w27, w4, w5]), (0, [w49, w11, w1, w2, w3, w4, w65]), (0, [w49, w11, w50, w2, w3, w4, w51]), (0, [w49, w11, w1, w73, w27, w4, w5]), (0, [w49, w1, w2, w3, w4, w51, w13]), (0, [w49, w52, w1, w24, w27, w4, w5]), (0, [w49, w52, w24, w39, w3, w4, w5]), (0, [w49, w52, w11, w39, w3, w30, w5]), (0, [w49, w52, w11, w1, w3, w30, w26])], [(0, [w11, w64, w1, w2, w6, w7, w51]), (0, [w52, w11, w47, w2, w6, w7, w48]), (1, [w49, w11, w1, w2, w17, w51])], [], [(0, [w35, w8, w11, w1, w2, w10, w34]), (0, [w11, w47, w2, w6, w3, w4, w51]), (0, [w52, w11, w47, w2, w7, w17, w5]), (0, [w52, w11, w47, w2, w7, w10, w5])], [(0, [w52, w11, w22, w2, w3, w4, w5]), (0, [w52, w11, w47, w2, w3, w4, w13])], [(0, [w11, w62, w47, w2, w6, w7, w5]), (1, [w52, w11, w47, w2, w17, w5])], []]]
def c6_1 : List (List (List Entry)) :=
  [[[], [(0, [w52, w8, w11, w1, w2, w10, w34]), (0, [w52, w8, w1, w47, w2, w10, w13]), (0, [w49, w11, w50, w2, w3, w7, w5]), (0, [w49, w8, w11, w50, w2, w17, w5]), (0, [w49, w8, w11, w50, w2, w33, w10])], [(0, [w52, w11, w47, w2, w3, w4, w36]), (0, [w49, w11, w50, w2, w27, w4, w5]), (0, [w49, w11, w2, w82, w3, w4, w5]), (0, [w49, w11, w50, w2, w3, w4, w26])], [(0, [w35, w11, w1, w2, w6, w7, w51]), (0, [w11, w1, w2, w6, w7, w51, w34])], [], [(0, [w11, w22, w2, w6, w4, w7, w5]), (0, [w49, w35, w8, w1, w2, w10, w13])], [], [], [], [(0, [w35, w1, w2, w6, w3, w4, w13]), (0, [w8, w1, w73, w24, w6, w4, w48]), (0, [w8, w11, w1, w73, w31, w4, w48]), (0, [w8, w11, w1, w73, w6, w30, w48]), (0, [w8, w11, w1, w2, w73, w10, w48]), (0, [w52, w8, w1, w24, w31, w4, w48]), (0, [w52, w8, w1, w24, w6, w30, w48]), (0, [w52, w8, w1, w2, w24, w10, w48]), (0, [w52, w8, w11, w1, w31, w30, w48]), (0, [w52, w8, w11, w1, w2, w48, w32]), (0, [w49, w52, w1, w23, w6, w4, w40]), (0, [w49, w52, w23, w39, w6, w4, w13]), (0, [w49, w52, w1, w2, w3, w17, w13]), (0, [w49, w52, w1, w2, w3, w10, w13]), (0, [w49, w52, w8, w39, w6, w4, w40])], [(0, [w52, w1, w2, w79, w3, w4, w13]), (0, [w49, w1, w2, w73, w3, w4, w13]), (0, [w49, w52, w11, w39, w27, w4, w5]), (0, [w49, w52, w11, w1, w27, w4, w26]), (0, [w52, w1, w2, w3, w4, w13, w63]), (0, [w49, w52, w1, w2, w3, w30, w13]), (0, [w49, w52, w11, w39, w3, w4, w26])], [(0, [w35, w11, w22, w2, w6, w7, w5]), (0, [w11, w1, w2, w37, w6, w7, w5]), (0, [w35, w1, w2, w24, w6, w7, w5]), (0, [w35, w11, w1, w2, w31, w7, w5]), (0, [w11, w1, w79, w73, w6, w7, w5]), (0, [w52, w1, w79, w24, w6, w7, w5]), (0, [w52, w11, w1, w79, w31, w7, w5]), (0, [w49, w1, w73, w24, w6, w7, w5]), (0, [w49, w11, w1, w73, w31, w7, w5]), (0, [w49, w52, w1, w24, w31, w7, w5])], [], [], [(0, [w61, w52, w1, w2, w3, w4, w13])], [(0, [w55, w11, w1, w2, w6, w7, w5]), (0, [w52, w56, w1, w2, w6, w7, w5]), (0, [w52, w11, w58, w2, w6, w7, w5]), (0, [w52, w11, w1, w59, w6, w7, w5]), (0, [w52, w11, w1, w2, w6, w7, w60]), (0, [w8, w11, w50, w2, w3, w4, w48])]],
   [[(0, [w52, w11, w22, w2, w6, w7, w5]), (0, [w52, w11, w47, w2, w6, w7, w13])], [(0, [w8, w11, w50, w2, w6, w10, w48])], [(0, [w8, w50, w2, w24, w6, w4, w48]), (0, [w8, w11, w50, w2, w31, w4, w48]), (0, [w8, w11, w50, w2, w6, w30, w48])], [], [(0, [w11, w50, w2, w79, w6, w7, w5]), (0, [w70, w11, w1, w2, w6, w7, w48]), (0, [w49, w50, w2, w24, w6, w7, w5]), (0, [w49, w11, w50, w2, w31, w7, w5])], [], [(0, [w8, w66, w47, w2, w6, w4, w5]), (0, [w8, w11, w67, w2, w6, w4, w5]), (0, [w8, w11, w47, w68, w6, w4, w5]), (0, [w8, w11, w47, w2, w6, w4, w69]), (0, [w70, w8, w11, w47, w2, w10, w5])], [(0, [w49, w11, w1, w2, w3, w4, w77])], [(0, [w61, w11, w50, w2, w6, w7, w5])], [], [(0, [w8, w11, w1, w2, w6, w4, w21]), (0, [w8, w1, w22, w2, w6, w4, w13]), (0, [w8, w1, w2, w6, w4, w34, w13]), (0, [w8, w11, w50, w2, w6, w4, w34]), (0, [w8, w47, w50, w2, w6, w4, w13]), (0, [w52, w8, w11, w1, w31, w4, w78]), (0, [w52, w8, w11, w1, w6, w30, w78]), (0, [w52, w8, w11, w1, w2, w10, w78]), (0, [w8, w11, w50, w2, w6, w4, w29]), (0, [w11, w1, w73, w23, w6, w4, w48]), (0, [w52, w1, w23, w24, w6, w4, w48]), (0, [w52, w11, w1, w2, w23, w10, w48]), (0, [w52, w8, w24, w39, w6, w4, w48]), (0, [w52, w8, w11, w39, w31, w4, w48]), (0, [w52, w8, w11, w39, w6, w30, w48]), (0, [w52, w8, w11, w2, w39, w10, w48]), (0, [w49, w52, w1, w2, w3, w7, w13]), (0, [w49, w52, w8, w1, w2, w17, w13])], [(0, [w11, w1, w22, w2, w3, w4, w5]), (1, [w11, w1, w2, w6, w7, w34]), (0, [w11, w1, w2, w3, w4, w5, w34]), (0, [w49, w11, w47, w2, w3, w4, w51]), (0, [w11, w47, w50, w2, w3, w4, w5]), (0, [w11, w1, w2, w3, w4, w48, w51]), (0, [w49, w11, w1, w2, w4, w17, w51]), (0, [w49, w52, w1, w2, w27, w4, w13]), (0, [w49, w52, w1, w2, w3, w4, w40]), (0, [w49, w52, w2, w39, w3, w4, w13])], [(0, [w35, w11, w1, w2, w6, w28, w5]), (0, [w35, w11, w2, w39, w6, w7, w5]), (0, [w35, w11, w1, w2, w6, w7, w26]), (0, [w52, w11, w1, w79, w6, w28, w5]), (0, [w49, w11, w1, w2, w6, w7, w65]), (0, [w49, w11, w50, w2, w6, w7, w51]), (0, [w49, w11, w1, w73, w6, w28, w5]), (0, [w49, w1, w2, w6, w7, w51, w13]), (0, [w49, w52, w1, w24, w6, w28, w5]), (0, [w49, w52, w24, w39, w6, w7, w5]), (0, [w49, w52, w11, w39, w31, w7, w5]), (0, [w49, w52, w11, w1, w31, w7, w26])], [(1, [w8, w11, w47, w2, w10, w51]), (0, [w49, w11, w1, w2, w17, w5, w51])], [], [(0, [w35, w11, w1, w2, w3, w4, w34]), (0, [w52, w11, w47, w2, w4, w17, w5])]],
   [[], [(0, [w61, w52, w1, w2, w6, w7, w13])], [(0, [w61, w52, w11, w1, w2, w17, w5]), (0, [w8, w11, w50, w2, w6, w7, w48])], [(0, [w52, w8, w11, w1, w2, w10, w71]), (0, [w8, w11, w50, w2, w6, w4, w78]), (0, [w11, w50, w2, w23, w6, w4, w48]), (0, [w8, w11, w2, w82, w6, w4, w48])], [(0, [w52, w11, w1, w2, w3, w4, w34]), (0, [w52, w1, w47, w2, w3, w4, w13])], [(0, [w52, w11, w47, w2, w6, w7, w36]), (0, [w49, w11, w50, w2, w6, w28, w5]), (0, [w49, w11, w2, w82, w6, w7, w5]), (0, [w49, w11, w50, w2, w6, w7, w26])], [(0, [w49, w52, w11, w1, w2, w17, w51])], [(0, [w35, w8, w11, w1, w2, w10, w48]), (0, [w8, w11, w1, w2, w10, w48, w34])], [(0, [w49, w35, w1, w2, w3, w4, w13])], [], [(1, [w35, w8, w1, w2, w10, w13])], [(0, [w8, w11, w20, w1, w2, w10, w5]), (0, [w8, w64, w62, w1, w2, w10, w5]), (0, [w52, w11, w1, w23, w6, w4, w78]), (0, [w52, w11, w23, w39, w6, w4, w48]), (0, [w52, w11, w1, w2, w3, w17, w48]), (0, [w52, w11, w1, w2, w3, w10, w48]), (0, [w49, w8, w1, w2, w10, w13, w65])], [(0, [w11, w1, w2, w73, w3, w4, w48]), (0, [w52, w1, w2, w24, w3, w4, w48]), (0, [w52, w11, w1, w2, w3, w30, w48])], [(0, [w35, w11, w1, w2, w6, w17, w5]), (0, [w52, w1, w2, w79, w6, w7, w13]), (0, [w49, w1, w2, w73, w6, w7, w13]), (0, [w49, w52, w11, w39, w6, w28, w5]), (0, [w49, w52, w11, w1, w6, w28, w26]), (0, [w52, w1, w2, w6, w7, w13, w63]), (0, [w49, w52, w1, w2, w31, w7, w13]), (0, [w49, w52, w11, w39, w6, w7, w26])], [(0, [w52, w11, w1, w2, w79, w17, w5]), (0, [w49, w11, w1, w2, w73, w17, w5]), (0, [w49, w52, w1, w2, w24, w17, w5]), (0, [w49, w52, w8, w11, w1, w2, w42])], []],
   [[(1, [w11, w47, w2, w3, w4, w51]), (0, [w8, w11, w47, w2, w10, w5, w51]), (0, [w49, w8, w11, w50, w2, w10, w48])], [], [(0, [w35, w11, w1, w2, w6, w7, w34])], [], [(0, [w8, w11, w64, w50, w2, w10, w5]), (0, [w11, w50, w2, w6, w3, w4, w48])], [], [(0, [w49, w11, w50, w2, w6, w17, w5])], [], [], [(0, [w70, w11, w47, w2, w3, w4, w5])], [(0, [w49, w11, w1, w2, w6, w7, w77])], [(0, [w19, w11, w1, w2, w6, w4, w5])], [(0, [w11, w1, w2, w6, w4, w7, w34]), (0, [w8, w11, w47, w2, w6, w4, w34]), (0, [w8, w11, w47, w2, w6, w4, w29]), (0, [w8, w11, w50, w2, w6, w4, w71]), (0, [w52, w11, w1, w2, w3, w7, w48]), (0, [w52, w8, w11, w1, w2, w17, w48])], [(0, [w52, w11, w1, w2, w3, w4, w78]), (0, [w52, w11, w1, w2, w27, w4, w48]), (0, [w52, w11, w2, w39, w3, w4, w48])], [(0, [w11, w1, w22, w2, w6, w7, w5]), (0, [w11, w1, w2, w6, w7, w5, w34]), (0, [w8, w11, w47, w2, w4, w10, w51]), (0, [w49, w11, w47, w2, w6, w7, w51]), (0, [w11, w47, w50, w2, w6, w7, w5]), (0, [w11, w1, w2, w6, w7, w48, w51]), (0, [w49, w52, w1, w2, w6, w28, w13]), (0, [w49, w52, w1, w2, w6, w7, w40]), (0, [w49, w52, w2, w39, w6, w7, w13])], [(0, [w49, w52, w11, w1, w2, w5, w41]), (0, [w49, w52, w11, w2, w39, w17, w5]), (0, [w49, w52, w11, w1, w2, w17, w26])]],
   [[], [(0, [w8, w11, w1, w2, w6, w4, w54]), (0, [w8, w56, w1, w2, w6, w4, w51]), (0, [w8, w11, w58, w2, w6, w4, w51]), (0, [w8, w11, w1, w59, w6, w4, w51]), (0, [w61, w8, w11, w1, w2, w10, w51]), (0, [w8, w47, w73, w24, w6, w4, w5]), (0, [w8, w11, w47, w73, w31, w4, w5]), (0, [w8, w11, w47, w73, w6, w30, w5]), (0, [w8, w11, w47, w2, w73, w10, w5]), (0, [w52, w8, w47, w24, w31, w4, w5]), (0, [w52, w8, w47, w24, w6, w30, w5]), (0, [w52, w8, w47, w2, w24, w10, w5]), (0, [w52, w8, w11, w47, w31, w30, w5]), (0, [w52, w8, w11, w47, w2, w5, w32])], [], [], [], [], [(0, [w52, w11, w1, w2, w3, w4, w71])], [(0, [w8, w11, w22, w2, w3, w4, w5]), (0, [w52, w11, w1, w2, w6, w7, w34]), (0, [w52, w1, w47, w2, w6, w7, w13])], [(0, [w52, w11, w1, w47, w2, w17, w5])], [(0, [w52, w8, w11, w47, w2, w10, w51]), (0, [w49, w8, w11, w50, w2, w10, w77])], [(0, [w35, w11, w1, w2, w3, w4, w48]), (0, [w11, w1, w2, w3, w4, w48, w34])], [(0, [w35, w8, w1, w2, w4, w10, w13]), (0, [w49, w35, w1, w2, w6, w7, w13])], [(0, [w49, w35, w11, w1, w2, w17, w5])], [(0, [w8, w20, w1, w2, w6, w4, w13]), (1, [w35, w1, w2, w3, w4, w13]), (0, [w35, w8, w11, w1, w2, w10, w13]), (0, [w35, w8, w1, w2, w10, w5, w13]), (0, [w35, w8, w11, w50, w2, w10, w5]), (0, [w52, w8, w64, w1, w2, w10, w13]), (0, [w8, w1, w79, w24, w6, w4, w51]), (0, [w8, w11, w1, w79, w31, w4, w51]), (0, [w8, w11, w1, w79, w6, w30, w51]), (0, [w8, w11, w1, w2, w79, w10, w51]), (0, [w49, w8, w62, w1, w2, w10, w13]), (0, [w8, w11, w50, w22, w2, w10, w5]), (0, [w49, w8, w1, w24, w31, w4, w51]), (0, [w49, w8, w1, w24, w6, w30, w51]), (0, [w49, w8, w1, w2, w24, w10, w51]), (0, [w49, w8, w11, w1, w31, w30, w51]), (0, [w49, w8, w11, w1, w2, w51, w32])], [(0, [w11, w20, w1, w2, w3, w4, w5]), (0, [w64, w62, w1, w2, w3, w4, w5]), (0, [w49, w1, w2, w3, w4, w13, w65])], [(0, [w11, w1, w2, w73, w6, w7, w48]), (0, [w52, w1, w2, w24, w6, w7, w48]), (0, [w52, w11, w1, w2, w31, w7, w48]), (0, [w49, w52, w1, w2, w6, w17, w13])]],
   [[(0, [w52, w11, w1, w2, w6, w7, w78]), (0, [w52, w11, w1, w2, w6, w28, w48]), (0, [w52, w11, w2, w39, w6, w7, w48])], [(0, [w49, w52, w11, w1, w2, w33, w17]), (0, [w49, w52, w11, w1, w2, w17, w5])], [(0, [w35, w8, w11, w1, w2, w10, w36]), (0, [w8, w11, w22, w2, w6, w4, w51]), (0, [w8, w11, w47, w2, w6, w4, w65]), (0, [w11, w47, w73, w23, w6, w4, w5]), (0, [w52, w47, w23, w24, w6, w4, w5]), (0, [w52, w11, w47, w2, w23, w10, w5]), (0, [w52, w8, w24, w74, w6, w4, w5]), (0, [w52, w8, w11, w74, w31, w4, w5]), (0, [w52, w8, w11, w74, w6, w30, w5]), (0, [w52, w8, w11, w2, w74, w10, w5]), (0, [w52, w8, w11, w47, w31, w4, w26]), (0, [w52, w8, w11, w47, w6, w30, w26]), (0, [w52, w8, w11, w47, w2, w10, w26])], [(1, [w11, w47, w2, w6, w7, w51]), (0, [w11, w47, w2, w3, w4, w5, w51]), (0, [w49, w11, w50, w2, w3, w4, w48])], [], [(1, [w8, w11, w50, w2, w10, w48])], [(0, [w52, w35, w8, w1, w2, w10, w13]), (0, [w8, w64, w50, w2, w6, w4, w13]), (0, [w49, w8, w11, w50, w2, w10, w13])], [(0, [w11, w64, w50, w2, w3, w4, w5])], [], [(0, [w8, w11, w22, w2, w6, w10, w5])], [(0, [w8, w0, w1, w2, w6, w4, w5]), (0, [w8, w11, w12, w2, w6, w4, w5]), (0, [w8, w11, w1, w14, w6, w4, w5]), (0, [w8, w11, w1, w2, w6, w4, w15]), (0, [w16, w8, w11, w1, w2, w10, w5]), (0, [w8, w22, w2, w24, w6, w4, w5]), (0, [w8, w11, w22, w2, w31, w4, w5]), (0, [w8, w11, w22, w2, w6, w30, w5])], [], [(0, [w70, w11, w47, w2, w6, w7, w5])], [], [(0, [w35, w11, w1, w2, w10, w17, w5]), (0, [w11, w1, w79, w23, w6, w4, w51]), (0, [w49, w8, w11, w1, w31, w4, w72]), (0, [w49, w8, w11, w1, w6, w30, w72]), (0, [w49, w8, w11, w1, w2, w10, w72]), (0, [w49, w1, w23, w24, w6, w4, w51]), (0, [w49, w11, w1, w2, w23, w10, w51]), (0, [w49, w8, w24, w39, w6, w4, w51]), (0, [w49, w8, w11, w39, w31, w4, w51]), (0, [w49, w8, w11, w39, w6, w30, w51]), (0, [w49, w8, w11, w2, w39, w10, w51])], []],
   [[(0, [w35, w11, w1, w2, w3, w4, w13]), (0, [w35, w1, w2, w3, w4, w5, w13]), (1, [w35, w1, w2, w6, w7, w13]), (0, [w35, w11, w50, w2, w3, w4, w5]), (0, [w52, w64, w1, w2, w3, w4, w13]), (0, [w11, w1, w2, w79, w3, w4, w51]), (0, [w49, w62, w1, w2, w3, w4, w13]), (0, [w11, w50, w22, w2, w3, w4, w5]), (0, [w49, w1, w2, w24, w3, w4, w51]), (0, [w49, w11, w1, w2, w3, w30, w51])], [(0, [w11, w20, w1, w2, w6, w7, w5]), (1, [w35, w11, w1, w2, w17, w5]), (0, [w64, w62, w1, w2, w6, w7, w5]), (0, [w52, w11, w1, w2, w6, w17, w48]), (0, [w49, w1, w2, w6, w7, w13, w65])], [], [(0, [w52, w11, w23, w74, w6, w4, w5]), (0, [w52, w11, w47, w23, w6, w4, w26]), (0, [w52, w11, w47, w2, w3, w17, w5]), (0, [w52, w11, w47, w2, w3, w10, w5])], [(0, [w61, w11, w1, w2, w3, w4, w51]), (0, [w11, w47, w2, w73, w3, w4, w5]), (0, [w52, w47, w2, w24, w3, w4, w5]), (0, [w52, w11, w47, w2, w3, w30, w5])], [], [], [(0, [w8, w11, w1, w47, w2, w10, w51]), (0, [w49, w11, w50, w2, w10, w17, w5])], [], [(0, [w52, w11, w1, w2, w6, w7, w71])], [(0, [w8, w11, w22, w2, w6, w7, w5])], [(0, [w11, w22, w2, w23, w6, w4, w5]), (0, [w8, w11, w2, w25, w6, w4, w5]), (0, [w8, w11, w22, w2, w6, w4, w26]), (0, [w49, w8, w11, w50, w2, w10, w36])], [(0, [w52, w11, w47, w2, w3, w4, w51]), (0, [w49, w11, w50, w2, w3, w4, w77])], [(0, [w35, w11, w1, w2, w6, w7, w48]), (0, [w11, w1, w2, w6, w7, w48, w34])], [], [(0, [w35, w11, w1, w2, w7, w17, w5]), (0, [w35, w11, w1, w2, w7, w10, w5]), (0, [w8, w1, w2, w6, w4, w13, w21]), (0, [w35, w8, w11, w47, w2, w10, w5]), (0, [w8, w11, w47, w22, w2, w10, w5]), (0, [w8, w11, w62, w1, w2, w10, w48]), (0, [w49, w11, w1, w23, w6, w4, w72]), (0, [w49, w11, w23, w39, w6, w4, w51]), (0, [w49, w11, w1, w2, w3, w17, w51]), (0, [w49, w11, w1, w2, w3, w10, w51]), (0, [w8, w1, w2, w6, w4, w63, w65])]],
   [[(0, [w8, w11, w47, w2, w6, w4, w77]), (0, [w49, w11, w1, w2, w3, w7, w51]), (0, [w49, w8, w11, w1, w2, w17, w51]), (0, [w49, w52, w1, w2, w10, w17, w13])], [(0, [w49, w11, w1, w2, w3, w4, w72]), (0, [w49, w11, w1, w2, w27, w4, w51]), (0, [w49, w11, w2, w39, w3, w4, w51])], [], [], [(0, [w11, w47, w2, w6, w4, w7, w51]), (0, [w52, w11, w47, w2, w3, w7, w5]), (0, [w52, w8, w11, w47, w2, w17, w5]), (0, [w52, w8, w11, w47, w2, w33, w10])], [(0, [w35, w11, w1, w2, w3, w4, w36]), (0, [w52, w11, w47, w2, w27, w4, w5]), (0, [w52, w11, w2, w74, w3, w4, w5]), (0, [w52, w11, w47, w2, w3, w4, w26])], [(0, [w11, w47, w2, w6, w7, w5, w51]), (0, [w8, w11, w50, w2, w4, w10, w48]), (0, [w49, w11, w50, w2, w6, w7, w48])], [], [(0, [w49, w8, w11, w22, w2, w10, w5]), (1, [w11, w50, w2, w3, w4, w48]), (0, [w8, w11, w50, w2, w10, w5, w48]), (0, [w49, w11, w50, w2, w7, w17, w5]), (0, [w49, w11, w50, w2, w7, w10, w5])], [(0, [w52, w35, w1, w2, w3, w4, w13]), (0, [w49, w11, w50, w2, w3, w4, w13])], [(0, [w11, w64, w50, w2, w6, w7, w5]), (1, [w49, w11, w50, w2, w17, w5])], [], [(0, [w16, w8, w1, w2, w6, w4, w13]), (0, [w11, w22, w2, w6, w3, w4, w5])], [(0, [w16, w11, w1, w2, w3, w4, w5])], [(0, [w8, w11, w1, w2, w3, w4, w34])], []]]
def T6 : Tab := (15, 16, c6_0 ++ c6_1)
def c7_0 : List (List (List Entry)) :=
  [[[(0, [w49, w8, w11, w1, w2, w3, w4, w51])], [(0, [w35, w11, w1, w2, w6, w3, w4, w5]), (0, [w52, w35, w8, w11, w1, w2, w10, w5]), (0, [w8, w11, w64, w50, w2, w6, w4, w5]), (0, [w52, w8, w11, w47, w2, w6, w4, w36]), (0, [w52, w8, w11, w1, w47, w2, w10, w5]), (0, [w84, w8, w11, w1, w2, w6, w4, w5]), (0, [w49, w8, w66, w1, w2, w6, w4, w5]), (0, [w49, w8, w11, w80, w2, w6, w4, w5]), (0, [w49, w8, w11, w1, w68, w6, w4, w5]), (0, [w49, w8, w11, w1, w2, w6, w4, w69]), (0, [w49, w70, w8, w11, w1, w2, w10, w5]), (1, [w49, w11, w50, w2, w3, w4, w5]), (0, [w49, w8, w11, w2, w82, w6, w4, w5]), (0, [w49, w52, w11, w1, w2, w3, w10, w5]), (0, [w49, w52, w8, w11, w39, w6, w4, w26])], [(0, [w49, w52, w1, w2, w6, w7, w5, w13])], [(0, [w52, w8, w1, w2, w6, w4, w48, w13]), (0, [w49, w11, w50, w2, w23, w6, w4, w5]), (0, [w49, w52, w11, w1, w23, w6, w4, w26]), (0, [w49, w52, w1, w2, w6, w4, w7, w13])], [], [(0, [w49, w8, w1, w50, w2, w6, w4, w13]), (0, [w49, w52, w11, w23, w39, w6, w4, w5])], [(0, [w49, w8, w11, w50, w2, w4, w10, w5])], [(0, [w61, w52, w8, w1, w2, w6, w4, w13]), (0, [w8, w11, w47, w2, w6, w4, w5, w51]), (0, [w49, w8, w11, w50, w2, w6, w4, w48]), (0, [w49, w52, w11, w1, w2, w3, w17, w5])], [(0, [w52, w8, w11, w47, w2, w3, w4, w5]), (0, [w49, w52, w11, w50, w2, w6, w7, w5]), (0, [w49, w52, w11, w1, w2, w6, w7, w13])], [(0, [w49, w35, w8, w11, w1, w2, w10, w5]), (0, [w52, w8, w11, w1, w2, w6, w4, w63]), (0, [w52, w8, w1, w2, w79, w6, w4, w13]), (0, [w52, w8, w11, w50, w2, w6, w4, w48]), (0, [w49, w8, w11, w50, w2, w6, w4, w26]), (0, [w49, w8, w1, w2, w73, w6, w4, w13]), (0, [w52, w8, w1, w2, w6, w4, w13, w63]), (0, [w49, w52, w8, w1, w2, w31, w4, w13]), (0, [w49, w52, w8, w1, w2, w6, w30, w13])]],
   [[(0, [w49, w52, w11, w1, w2, w3, w4, w26])], [(0, [w49, w8, w11, w1, w2, w6, w10, w51])], [(1, [w35, w11, w1, w2, w6, w7, w5]), (0, [w52, w11, w64, w1, w2, w3, w4, w5]), (0, [w49, w11, w62, w1, w2, w3, w4, w5]), (0, [w49, w52, w11, w2, w39, w3, w4, w5])], [(1, [w52, w8, w11, w1, w2, w10, w48]), (0, [w49, w52, w8, w1, w2, w6, w7, w13])], [(0, [w49, w52, w11, w1, w2, w27, w4, w5])], [], [], [], [(0, [w49, w52, w11, w1, w2, w3, w4, w48])], [(1, [w8, w11, w22, w2, w6, w4, w5]), (0, [w52, w8, w11, w47, w2, w6, w10, w5])]],
   [[(0, [w35, w8, w11, w1, w2, w6, w4, w36]), (0, [w52, w8, w11, w1, w2, w6, w4, w34]), (0, [w8, w11, w62, w47, w2, w6, w4, w5]), (1, [w52, w11, w47, w2, w3, w4, w5]), (0, [w52, w8, w11, w2, w74, w6, w4, w5]), (0, [w49, w8, w11, w1, w2, w6, w4, w72]), (0, [w49, w52, w8, w11, w1, w2, w10, w36])], [(0, [w52, w11, w1, w2, w79, w6, w7, w5]), (0, [w49, w11, w1, w2, w73, w6, w7, w5]), (0, [w49, w52, w1, w2, w24, w6, w7, w5]), (0, [w49, w52, w11, w1, w2, w31, w7, w5])], [(0, [w49, w35, w8, w1, w2, w6, w4, w13]), (0, [w8, w11, w64, w1, w2, w6, w4, w51]), (0, [w52, w11, w47, w2, w23, w6, w4, w5]), (0, [w8, w11, w1, w2, w73, w6, w4, w48]), (0, [w52, w8, w1, w2, w24, w6, w4, w48]), (0, [w52, w8, w11, w1, w2, w31, w4, w48]), (0, [w52, w8, w11, w1, w2, w6, w30, w48]), (1, [w49, w11, w1, w2, w3, w4, w51]), (0, [w49, w8, w11, w2, w39, w6, w4, w51])], [], [(0, [w52, w35, w8, w1, w2, w6, w4, w13]), (0, [w52, w8, w1, w47, w2, w6, w4, w13]), (0, [w49, w70, w8, w1, w2, w6, w4, w13]), (0, [w49, w8, w11, w50, w2, w6, w4, w13]), (0, [w49, w11, w1, w2, w23, w6, w4, w51]), (0, [w49, w52, w1, w2, w6, w3, w4, w13]), (0, [w49, w52, w11, w1, w2, w10, w17, w5])], [(0, [w52, w8, w11, w47, w2, w4, w10, w5]), (0, [w49, w52, w11, w47, w2, w6, w7, w5]), (0, [w52, w11, w1, w2, w6, w7, w5, w48])], [(0, [w52, w8, w11, w47, w2, w6, w4, w48]), (0, [w52, w11, w1, w2, w6, w4, w7, w48]), (0, [w49, w8, w11, w1, w2, w10, w5, w51])], [(0, [w35, w8, w11, w1, w2, w3, w4, w5]), (0, [w49, w11, w1, w50, w2, w6, w7, w5]), (0, [w49, w8, w11, w1, w2, w4, w10, w51])], [(0, [w16, w8, w11, w1, w2, w6, w4, w5]), (0, [w49, w8, w11, w1, w2, w6, w4, w34]), (0, [w52, w8, w11, w47, w2, w6, w4, w26]), (0, [w8, w11, w1, w50, w2, w6, w4, w48])], [(0, [w61, w52, w11, w1, w2, w6, w7, w5]), (0, [w49, w52, w11, w1, w2, w6, w7, w51])]],
   [[(1, [w8, w11, w47, w2, w6, w4, w51])], [], [], [], [], [(0, [w49, w52, w11, w50, w2, w3, w4, w5]), (0, [w49, w52, w11, w1, w2, w3, w4, w13]), (1, [w49, w52, w1, w2, w6, w7, w13])], [(0, [w52, w8, w11, w1, w2, w6, w7, w48])], [], [(0, [w35, w8, w11, w1, w2, w6, w10, w5]), (1, [w49, w8, w11, w50, w2, w10, w5])], [(0, [w49, w52, w1, w2, w3, w4, w5, w13])]],
   [[(0, [w49, w52, w8, w1, w2, w3, w4, w13])], [(0, [w35, w11, w1, w2, w23, w6, w4, w5]), (0, [w49, w8, w11, w22, w2, w6, w4, w5]), (0, [w52, w11, w1, w79, w23, w6, w4, w5]), (0, [w8, w11, w1, w2, w6, w4, w48, w34]), (0, [w8, w11, w50, w2, w6, w4, w5, w48]), (0, [w49, w11, w50, w2, w6, w4, w7, w5]), (0, [w49, w11, w1, w73, w23, w6, w4, w5]), (0, [w49, w52, w1, w23, w24, w6, w4, w5]), (0, [w49, w52, w11, w1, w2, w23, w10, w5])], [], [(0, [w52, w8, w11, w22, w2, w6, w4, w5]), (0, [w52, w8, w11, w47, w2, w6, w4, w13])], [(0, [w35, w8, w11, w1, w2, w4, w10, w5]), (0, [w49, w35, w11, w1, w2, w6, w7, w5])], [(0, [w35, w8, w11, w1, w2, w6, w4, w48]), (0, [w61, w8, w11, w50, w2, w6, w4, w5]), (0, [w49, w52, w8, w11, w1, w2, w10, w48]), (0, [w49, w8, w11, w1, w2, w6, w4, w65]), (0, [w49, w8, w11, w50, w2, w6, w4, w51]), (0, [w49, w8, w1, w2, w6, w4, w13, w65])], [(0, [w52, w35, w11, w1, w2, w6, w7, w5]), (0, [w52, w11, w1, w47, w2, w6, w7, w5]), (0, [w49, w70, w11, w1, w2, w6, w7, w5]), (0, [w49, w52, w11, w1, w2, w6, w17, w5])], [(0, [w35, w8, w11, w1, w2, w6, w4, w26]), (0, [w52, w8, w11, w1, w2, w6, w4, w71]), (0, [w8, w11, w50, w2, w79, w6, w4, w5]), (0, [w70, w8, w11, w1, w2, w6, w4, w48]), (0, [w52, w11, w1, w2, w6, w3, w4, w48]), (0, [w49, w8, w50, w2, w24, w6, w4, w5]), (0, [w49, w8, w11, w50, w2, w31, w4, w5]), (0, [w49, w8, w11, w50, w2, w6, w30, w5]), (0, [w49, w52, w8, w11, w1, w31, w4, w26]), (0, [w49, w52, w8, w11, w1, w6, w30, w26]), (0, [w49, w52, w8, w11, w1, w2, w10, w26])], [], [(0, [w8, w11, w20, w1, w2, w6, w4, w5]), (1, [w35, w11, w1, w2, w3, w4, w5]), (0, [w35, w8, w11, w2, w39, w6, w4, w5]), (0, [w8, w64, w62, w1, w2, w6, w4, w5]), (0, [w52, w8, w11, w64, w1, w2, w10, w5]), (0, [w49, w8, w11, w62, w1, w2, w10, w5]), (0, [w49, w8, w1, w2, w6, w4, w51, w13]), (0, [w49, w52, w8, w24, w39, w6, w4, w5]), (0, [w49, w52, w8, w11, w39, w31, w4, w5]), (0, [w49, w52, w8, w11, w39, w6, w30, w5]), (0, [w49, w52, w8, w11, w2, w39, w10, w5])]],
   [[], [(0, [w49, w8, w11, w50, w2, w6, w7, w5]), (0, [w49, w52, w8, w1, w2, w6, w10, w13])], [(0, [w49, w52, w11, w47, w2, w3, w4, w5]), (0, [w52, w11, w1, w2, w3, w4, w5, w48]), (0, [w49, w52, w11, w1, w2, w4, w17, w5])], [], [(0, [w49, w11, w1, w50, w2, w3, w4, w5])], [], [(0, [w61, w52, w11, w1, w2, w3, w4, w5]), (0, [w49, w52, w11, w1, w2, w3, w4, w51])], [(1, [w52, w8, w11, w47, w2, w10, w5])], [(0, [w52, w11, w1, w2, w79, w3, w4, w5]), (1, [w52, w11, w1, w2, w6, w7, w48]), (0, [w49, w11, w1, w2, w73, w3, w4, w5]), (0, [w49, w52, w1, w2, w24, w3, w4, w5]), (0, [w49, w52, w11, w1, w2, w3, w30, w5])], [(1, [w49, w8, w11, w1, w2, w10, w51])]],
   [[(0, [w52, w11, w47, w2, w6, w4, w7, w5]), (0, [w52, w8, w11, w47, w2, w6, w4, w71]), (0, [w49, w8, w11, w50, w2, w6, w4, w77]), (0, [w49, w52, w8, w1, w2, w6, w4, w40]), (0, [w49, w52, w8, w11, w1, w2, w33, w10])], [(0, [w49, w11, w1, w2, w6, w7, w5, w51])], [(0, [w8, w11, w1, w22, w2, w6, w4, w5]), (0, [w35, w8, w11, w1, w2, w6, w4, w34]), (0, [w8, w11, w1, w2, w6, w4, w5, w34]), (0, [w35, w8, w11, w1, w2, w6, w4, w13]), (0, [w35, w8, w11, w50, w2, w6, w4, w5]), (0, [w52, w8, w64, w1, w2, w6, w4, w13]), (0, [w49, w8, w11, w47, w2, w6, w4, w51]), (0, [w8, w11, w47, w50, w2, w6, w4, w5]), (0, [w8, w11, w1, w2, w6, w4, w48, w51]), (0, [w49, w8, w62, w1, w2, w6, w4, w13]), (0, [w49, w11, w50, w2, w6, w3, w4, w5]), (0, [w49, w52, w8, w11, w50, w2, w10, w5]), (0, [w49, w11, w1, w2, w6, w4, w7, w51]), (1, [w49, w52, w1, w2, w3, w4, w13]), (0, [w49, w52, w11, w1, w2, w3, w7, w5]), (0, [w49, w52, w8, w11, w1, w2, w17, w5]), (0, [w49, w52, w8, w2, w39, w6, w4, w13]), (0, [w49, w52, w8, w11, w1, w2, w10, w13])], [(0, [w52, w8, w11, w1, w2, w3, w4, w48])], [(0, [w52, w8, w11, w47, w2, w6, w4, w51]), (0, [w49, w8, w11, w1, w2, w6, w4, w77]), (0, [w49, w52, w1, w2, w23, w6, w4, w13])], [(0, [w49, w52, w11, w1, w2, w6, w7, w36])], [(0, [w35, w8, w1, w2, w6, w4, w5, w13]), (0, [w61, w8, w11, w1, w2, w6, w4, w51]), (0, [w8, w11, w47, w2, w73, w6, w4, w5]), (0, [w52, w8, w47, w2, w24, w6, w4, w5]), (0, [w52, w8, w11, w47, w2, w31, w4, w5]), (0, [w52, w8, w11, w47, w2, w6, w30, w5]), (0, [w49, w52, w8, w1, w2, w10, w5, w13])], [(0, [w49, w52, w8, w1, w2, w4, w10, w13])], [(0, [w8, w11, w1, w2, w79, w6, w4, w51]), (0, [w8, w11, w50, w22, w2, w6, w4, w5]), (0, [w49, w8, w1, w2, w24, w6, w4, w51]), (0, [w49, w8, w11, w1, w2, w31, w4, w51]), (0, [w49, w8, w11, w1, w2, w6, w30, w51])], []],
   [[(0, [w52, w8, w11, w47, w2, w6, w7, w5])], [(0, [w49, w35, w11, w1, w2, w3, w4, w5])], [(0, [w49, w8, w11, w1, w2, w6, w7, w51])], [(0, [w52, w35, w11, w1, w2, w3, w4, w5]), (0, [w52, w11, w1, w47, w2, w3, w4, w5]), (0, [w49, w70, w11, w1, w2, w3, w4, w5]), (1, [w49, w11, w50, w2, w6, w7, w5])], [(1, [w8, w11, w50, w2, w6, w4, w48]), (0, [w52, w8, w11, w1, w2, w6, w10, w48])], [], [(1, [w35, w8, w11, w1, w2, w10, w5])], [], [], []]]
def c7_1 : List (List (List Entry)) :=
  [[[(0, [w52, w8, w11, w1, w2, w4, w10, w48]), (0, [w49, w52, w11, w1, w2, w6, w7, w48])], [(0, [w70, w8, w11, w47, w2, w6, w4, w5]), (0, [w52, w11, w47, w2, w6, w3, w4, w5]), (0, [w49, w8, w11, w50, w2, w6, w4, w36]), (0, [w49, w8, w11, w1, w50, w2, w10, w5])], [(0, [w49, w52, w11, w1, w2, w6, w7, w26])], [(0, [w35, w8, w11, w1, w2, w6, w4, w51]), (0, [w55, w8, w11, w1, w2, w6, w4, w5]), (0, [w52, w8, w56, w1, w2, w6, w4, w5]), (0, [w52, w8, w11, w58, w2, w6, w4, w5]), (0, [w52, w8, w11, w1, w59, w6, w4, w5]), (0, [w52, w8, w11, w1, w2, w6, w4, w60]), (0, [w61, w52, w8, w11, w1, w2, w10, w5]), (0, [w8, w11, w1, w47, w2, w6, w4, w51]), (0, [w52, w8, w11, w1, w2, w6, w4, w78]), (0, [w49, w11, w1, w2, w6, w3, w4, w51]), (0, [w49, w52, w8, w11, w1, w2, w10, w51])], [(0, [w52, w11, w64, w1, w2, w6, w7, w5]), (0, [w49, w11, w62, w1, w2, w6, w7, w5]), (1, [w49, w52, w11, w1, w2, w17, w5]), (0, [w49, w52, w11, w2, w39, w6, w7, w5])], [(0, [w35, w8, w11, w22, w2, w6, w4, w5]), (0, [w8, w11, w1, w2, w37, w6, w4, w5]), (0, [w35, w8, w1, w2, w24, w6, w4, w5]), (0, [w35, w8, w11, w1, w2, w31, w4, w5]), (0, [w35, w8, w11, w1, w2, w6, w30, w5]), (0, [w8, w11, w47, w22, w2, w6, w4, w5]), (0, [w8, w11, w1, w79, w73, w6, w4, w5]), (0, [w52, w8, w1, w79, w24, w6, w4, w5]), (0, [w52, w8, w11, w1, w79, w31, w4, w5]), (0, [w52, w8, w11, w1, w79, w6, w30, w5]), (0, [w52, w8, w11, w1, w2, w79, w10, w5]), (0, [w8, w11, w62, w1, w2, w6, w4, w48]), (1, [w52, w11, w1, w2, w3, w4, w48]), (0, [w52, w8, w11, w2, w39, w6, w4, w48]), (0, [w49, w8, w1, w73, w24, w6, w4, w5]), (0, [w49, w8, w11, w1, w73, w31, w4, w5]), (0, [w49, w8, w11, w1, w73, w6, w30, w5]), (0, [w49, w8, w11, w1, w2, w73, w10, w5]), (0, [w49, w52, w11, w1, w2, w7, w17, w5]), (0, [w49, w52, w8, w1, w24, w31, w4, w5]), (0, [w49, w52, w8, w1, w24, w6, w30, w5]), (0, [w49, w52, w8, w1, w2, w24, w10, w5]), (0, [w49, w52, w8, w11, w1, w31, w30, w5]), (0, [w49, w52, w8, w11, w1, w2, w5, w32])], [(0, [w49, w52, w11, w1, w2, w6, w28, w5])], [(0, [w52, w11, w1, w2, w23, w6, w4, w48])], [(0, [w49, w8, w11, w50, w2, w3, w4, w5])], [(0, [w35, w11, w1, w2, w6, w4, w7, w5]), (0, [w35, w8, w11, w47, w2, w6, w4, w5]), (0, [w49, w52, w8, w11, w47, w2, w10, w5]), (0, [w52, w8, w11, w1, w2, w10, w5, w48]), (0, [w8, w11, w1, w2, w6, w4, w51, w34]), (0, [w49, w52, w11, w1, w2, w7, w10, w5])]],
   [[], [], [(1, [w52, w11, w47, w2, w6, w7, w5]), (0, [w49, w52, w11, w1, w2, w3, w4, w36])], [], [(1, [w49, w11, w1, w2, w6, w7, w51])], [(1, [w8, w11, w1, w2, w6, w4, w34])], [], [], [(0, [w49, w11, w1, w2, w3, w4, w5, w51])], [(0, [w35, w8, w11, w1, w2, w6, w7, w5]), (1, [w35, w8, w1, w2, w6, w4, w13]), (0, [w49, w8, w11, w50, w2, w6, w10, w5]), (1, [w49, w52, w8, w1, w2, w10, w13])]]]
def T7 : Tab := (10, 10, c7_0 ++ c7_1)
def lvAll (k : ℕ) : Tab :=
  if k = 5 then T5 else if k = 6 then T6 else if k = 7 then T7 else (0, 0, [])

def lvUpTo (m k : ℕ) : Tab := if k < m then lvAll k else (0, 0, [])

theorem up0 : ∀ k, TabOK k (lvUpTo 0 k) := by
  intro k
  simp [lvUpTo, TabOK]

theorem up_step {m : ℕ} (h : ∀ k, TabOK k (lvUpTo m k)) (hm : TabOK m (lvAll m)) :
    ∀ k, TabOK k (lvUpTo (m + 1) k) := by
  intro k
  by_cases hk : k < m
  · have h' := h k
    simp only [lvUpTo, hk, ite_true] at h'
    simpa [lvUpTo, Nat.lt_succ_of_lt hk] using h'
  · by_cases hk2 : k = m
    · subst hk2
      simpa [lvUpTo] using hm
    · have hk3 : ¬ k < m + 1 := by omega
      simp [lvUpTo, hk3, TabOK]

theorem level_ok {K : ℕ} {T : Tab} (hup : ∀ k, TabOK k (lvUpTo K k))
    (hall : T.2.2.all (fun row => row.all (fun bk => bk.all (fun s => !(optO (lvUpTo K) K s.1 s.2)))) = true) :
    TabOK K T := by
  intro row hrow bk hbk s hs
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall row hrow) bk hbk) s hs
  cases ho : optimized K s.1 s.2
  · rfl
  · have h2 := optO_sound (lvUpTo K) hup K s.1 s.2 ho
    rw [h2] at h1
    exact absurd h1 (by decide)

theorem up1 : ∀ k, TabOK k (lvUpTo 1 k) := up_step up0 (by simp [lvAll, TabOK])
theorem up2 : ∀ k, TabOK k (lvUpTo 2 k) := up_step up1 (by simp [lvAll, TabOK])
theorem up3 : ∀ k, TabOK k (lvUpTo 3 k) := up_step up2 (by simp [lvAll, TabOK])
theorem up4 : ∀ k, TabOK k (lvUpTo 4 k) := up_step up3 (by simp [lvAll, TabOK])
theorem up5 : ∀ k, TabOK k (lvUpTo 5 k) := up_step up4 (by simp [lvAll, TabOK])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_0_ok : c5_0.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 5) 5 s.1 s.2)))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_1_ok : c5_1.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 5) 5 s.1 s.2)))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_2_ok : c5_2.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 5) 5 s.1 s.2)))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_3_ok : c5_3.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 5) 5 s.1 s.2)))) = true := by
  decide +kernel
theorem lev5 : TabOK 5 T5 := level_ok up5 (by
  simp only [T5, List.all_append, c5_0_ok, c5_1_ok, c5_2_ok, c5_3_ok, Bool.and_self])
theorem up6 : ∀ k, TabOK k (lvUpTo 6 k) := up_step up5 (by simpa [lvAll] using lev5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_0_ok : c6_0.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 6) 6 s.1 s.2)))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_1_ok : c6_1.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 6) 6 s.1 s.2)))) = true := by
  decide +kernel
theorem lev6 : TabOK 6 T6 := level_ok up6 (by
  simp only [T6, List.all_append, c6_0_ok, c6_1_ok, Bool.and_self])
theorem up7 : ∀ k, TabOK k (lvUpTo 7 k) := up_step up6 (by simpa [lvAll] using lev6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_0_ok : c7_0.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 7) 7 s.1 s.2)))) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_1_ok : c7_1.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 7) 7 s.1 s.2)))) = true := by
  decide +kernel
theorem lev7 : TabOK 7 T7 := level_ok up7 (by
  simp only [T7, List.all_append, c7_0_ok, c7_1_ok, Bool.and_self])
theorem up8 : ∀ k, TabOK k (lvUpTo 8 k) := up_step up7 (by simpa [lvAll] using lev7)
theorem up9 : ∀ k, TabOK k (lvUpTo 9 k) := up_step up8 (by simp [lvAll, TabOK])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != -1) || !(optO (lvUpTo 9) 9 (10 - l.length) (canon l))) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 9 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hsearch := optO_sound (lvUpTo 9) up9 _ _ _ (optimized_complete 9 (canon l) (10 - l.length) ((canon_perm l).nodup_iff.mpr hnd) (by rw [(canon_perm l).length_eq]; omega) (by rw [canon_toFinset, hlS]; exact hl3))
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  have hfull : cuts l = -1 := cuts_full (hlS ▸ hl3)
  rw [h4,hfull,hsearch] at hrow
  simp at hrow

end Size29689
end PEqualNP.Outside.L_meta_123343

theorem PEqualNP.Outside.L_meta_123343 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 6) => (29689 : ℕ).testBit (6 * u.val + v.val)) 9) := by
  rintro ⟨C, hc, hs, hr⟩
  exact PEqualNP.Outside.L_meta_123343.Size29689.no_small C hc hs hr
