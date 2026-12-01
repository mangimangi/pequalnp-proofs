import PEqualNP.Defs
import Mathlib.Tactic.Convert

namespace PEqualNP.Outside.L_meta_123333
namespace Size13109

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

abbrev W := BitVec 160

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 80 := ((x >>> 80) &&& ~~~x).setWidth 80

def cuts (ws : List W) : BitVec 80 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 80) ++ (0 : BitVec 80)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffffffff00c0300c0300c0300c03, 0xfffff00000000000f03c0f03c0f03c0f03c, 0xfffff000000000000000f03c0f03c0f03c0f03c0, 0x3ff0000000000003ff01004010040100401004, 0xffc0000000000000000002409024090240902409, 0x3ff00000ffc0010040100401004010040, 0xffc00000000000020882208822088220882, 0x3ff0000044110441104411044110, 0xffc000000088220882208822088220]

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

def differs (i : Fin 80) (w : W) : Prop :=
  w.getLsbD (80 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 80) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 80 + i.val < 160 := by omega
  have h₂ : i.val < 160 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (80 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (80 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 80, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 80) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 160 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 80)[j]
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
  z == 0 || z == BitVec.allOnes 160 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 160) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 160) :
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
    · exact ⟨BitVec.allOnes 160, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 160 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 160 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 160 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 160 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 160) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 160 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u : Fin 3) (v : Fin 6) : Bool := (13109 : ℕ).testBit (6*u.val + v.val)
def posL : List (Fin 3 × Fin 6) := [(0, 0), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (2, 0), (2, 1)]
def negL : List (Fin 3 × Fin 6) := [(0, 1), (0, 3), (1, 0), (1, 1), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5)]
def samp (k : Fin 160) : Fin 3 × Fin 6 :=
  if k.val < 80 then negL.getD (k.val % 10) (0,0) else posL.getD ((k.val-80)/10) (0,0)
theorem input_rows : ∀ k : Fin 160,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 160, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 160) :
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

end Size13109

namespace Size13109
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

def w0 : W := 0x3fffffffffc0010040100401004010040
def w1 : W := 0xffc00ffffffffff20c8320c8320c8320c83
def w2 : W := 0xfffff00000000000f03c0f03c0f03c0f03c
def w3 : W := 0x3ff0000000000003ff01004010040100401004
def w4 : W := 0xffc0000000000000000002409024090240902409
def w5 : W := 0xfffff000000000000000f03c0f03c0f03c0f03c0
def w6 : W := 0xffc00000000000020882208822088220882
def w7 : W := 0xffc0000000ffffffffff02c0b02c0b02c0b02c0b
def w8 : W := 0xffffffffff00c0300c0300c0300c03
def w9 : W := 0xfffff003fffffffffc00f03c0f03c0f03c0f03c0
def w10 : W := 0xfffffffc000000000000f0bc2f0bc2f0bc2f0bc2
def w11 : W := 0x3fffffff00000003ff0f03c0f03c0f03c0f03c
def w12 : W := 0xffc00fffff00000000000f43d0f43d0f43d0f43d
def w13 : W := 0x3ff00000ffc0010040100401004010040
def w14 : W := 0xffffffffff000000f03c0f03c0f03c0f03c
def w15 : W := 0xfffff003ff00000ffc00f03c0f03c0f03c0f03c0
def w16 : W := 0x3ffffffffffff003ff0f03c0f03c0f03c0f03c
def w17 : W := 0x3ff00000fffff003ff01004010040100401004
def w18 : W := 0xfffff00000fffff00000f03c0f03c0f03c0f03c0
def w19 : W := 0xfffff0000000000000000000000000
def w20 : W := 0x3fffffffffc00dc370dc370dc370dc370
def w21 : W := 0xfffff00000ffc00308c2308c2308c2308c2
def w22 : W := 0xfffff003fffffffffc00fc3f0fc3f0fc3f0fc3f0
def w23 : W := 0xfffff000000000000000000000000000000
def w24 : W := 0xffffffffff00000ffc00f0bc2f0bc2f0bc2f0bc2
def w25 : W := 0xffffffffff00000cf33ccf33ccf33ccf33c
def w26 : W := 0x3ffffffffffff003ffcf33ccf33ccf33ccf33c
def w27 : W := 0xfffff0000000000003ff0340d0340d0340d0340d
def w28 : W := 0xffc0000000000000000000000000000000000000
def w29 : W := 0xffc00ffffffffff00c0300c0300c0300c03
def w30 : W := 0xfffff00000ffc0010040100401004010040
def w31 : W := 0xfffff00000000000000000000000000000000000
def w32 : W := 0xffc0000000ffffffffff00c0300c0300c0300c03
def w33 : W := 0xfffff0000000000003ff01004010040100401004
def w34 : W := 0xfffff00000fffff00000fc3f0fc3f0fc3f0fc3f0
def w35 : W := 0x3ff00000fffff003ffcd334cd334cd334cd334
def w36 : W := 0xffffffffff00000003ff0f43d0f43d0f43d0f43d
def w37 : W := 0xffc00000000000000000000000000000000
def w38 : W := 0xfffff00000cc330cc330cc330cc330
def w39 : W := 0xffc00fffff00000000000f03c0f03c0f03c0f03c
def w40 : W := 0xfffffffc000000000000f03c0f03c0f03c0f03c0
def w41 : W := 0xffffffffff00000ffc00f03c0f03c0f03c0f03c0
def w42 : W := 0xffffffffff00000003ff0f03c0f03c0f03c0f03c
def w43 : W := 0xfffff003ff000004f13c4f13c4f13c4f13c
def w44 : W := 0xfffff00000003ff00000f43d0f43d0f43d0f43d0
def w45 : W := 0xfffffffc00000008f23c8f23c8f23c8f23c
def w46 : W := 0xfffff00000ffc0000000f83e0f83e0f83e0f83e0
def w47 : W := 0xffffffffff000008f23c8f23c8f23c8f23c
def w48 : W := 0xfffff00000fffff00000f83e0f83e0f83e0f83e0
def w49 : W := 0xfffff0000088220882208822088220
def w50 : W := 0x3ff003ffffc0010040100401004010040
def w51 : W := 0xffc000000088220882208822088220
def w52 : W := 0xfffff003ff003ffffc00f03c0f03c0f03c0f03c0
def w53 : W := 0x3fffffff003ff003ff0f03c0f03c0f03c0f03c
def w54 : W := 0x3ff00000003ff003ff01004010040100401004
def w55 : W := 0x3ff003ffffc0054150541505415054150
def w56 : W := 0x3ffffc00ffc0098260982609826098260
def w57 : W := 0xfffff003ff003ffffc00f43d0f43d0f43d0f43d0
def w58 : W := 0xfffff003ffffc00ffc00f83e0f83e0f83e0f83e0
def w59 : W := 0x3ffffc00ffc0010040100401004010040
def w60 : W := 0xffffffffff000004f13c4f13c4f13c4f13c
def w61 : W := 0x3ff00000ffc00003ff01004010040100401004
def w62 : W := 0x3ff00000ffc00003ff89224892248922489224
def w63 : W := 0x3fffffff003ff003ff4f13c4f13c4f13c4f13c
def w64 : W := 0x3ff00000003ff003ff45114451144511445114
def w65 : W := 0x3fffffffffc00003ff8f23c8f23c8f23c8f23c
def w66 : W := 0xfffff00000fffff00000f43d0f43d0f43d0f43d0
def w67 : W := 0xfffff0000044110441104411044110
def w68 : W := 0x3ff0000044110441104411044110
def w69 : W := 0xfffff003ffffc00ffc00f03c0f03c0f03c0f03c0
def w70 : W := 0x3fffffffffc00003ff0f03c0f03c0f03c0f03c
def w71 : W := 0xffc00fffff000000000000000000000000000000
def w72 : W := 0xfffffffc00000000000000000000000000000000
def w73 : W := 0xfffff003ff000000f03c0f03c0f03c0f03c
def w74 : W := 0xfffff00000003ff00000f03c0f03c0f03c0f03c0
def w75 : W := 0x3ff0000000000000000000000000
def w76 : W := 0xfffff00000ffc0000000f03c0f03c0f03c0f03c0
def w77 : W := 0xffc000000000000000000000000000
def w78 : W := 0xfffffffc00000000f03c0f03c0f03c0f03c
def c5_0 : List (List (List Entry)) :=
  [[[(0, [w8, w6, w2, w3, w4, w9]), (0, [w8, w6, w14, w3, w4, w15]), (0, [w8, w6, w2, w17, w4, w15]), (0, [w38, w8, w6, w11, w7, w15]), (0, [w38, w8, w13, w11, w4, w24]), (0, [w8, w2, w3, w4, w22, w24]), (0, [w38, w8, w37, w11, w4, w15]), (0, [w51, w8, w55, w11, w4, w24]), (0, [w8, w21, w43, w3, w4, w58]), (0, [w13, w1, w43, w3, w7, w46]), (0, [w13, w29, w45, w3, w4, w44]), (0, [w8, w30, w45, w3, w4, w44]), (0, [w67, w13, w1, w11, w4, w5]), (0, [w67, w8, w6, w3, w12, w15]), (0, [w68, w59, w1, w11, w4, w5]), (0, [w68, w8, w6, w3, w12, w69]), (0, [w68, w13, w1, w70, w4, w5]), (0, [w68, w8, w6, w61, w12, w15]), (0, [w68, w8, w56, w11, w4, w24]), (0, [w68, w51, w29, w11, w4, w15]), (0, [w68, w51, w8, w11, w4, w41])], [(0, [w8, w20, w2, w3, w4, w24]), (0, [w13, w29, w2, w3, w4, w34]), (0, [w8, w2, w30, w3, w4, w34]), (0, [w38, w29, w2, w3, w4, w15]), (0, [w38, w8, w2, w3, w4, w41]), (0, [w56, w1, w43, w3, w4, w15]), (0, [w67, w8, w6, w11, w4, w15]), (0, [w68, w8, w6, w11, w4, w69]), (0, [w68, w8, w6, w70, w4, w15])], [(0, [w8, w13, w25, w3, w12, w10]), (0, [w38, w8, w13, w11, w12, w10]), (0, [w49, w13, w1, w11, w4, w5]), (0, [w49, w8, w6, w3, w12, w15]), (0, [w51, w50, w1, w11, w4, w5]), (0, [w51, w8, w6, w3, w12, w52]), (0, [w51, w13, w1, w53, w4, w5]), (0, [w51, w8, w6, w54, w12, w15])], [(0, [w8, w0, w6, w3, w12, w5]), (0, [w8, w13, w6, w17, w12, w5]), (0, [w8, w13, w6, w3, w12, w18]), (0, [w8, w20, w21, w3, w12, w5]), (0, [w8, w13, w25, w11, w4, w10]), (0, [w8, w13, w3, w12, w34, w10]), (0, [w38, w8, w3, w12, w15, w24]), (0, [w38, w8, w3, w12, w15, w10]), (0, [w49, w8, w6, w11, w4, w15]), (0, [w51, w8, w6, w11, w4, w52]), (0, [w51, w8, w6, w53, w4, w15])], [(0, [w8, w0, w6, w11, w4, w5]), (0, [w8, w13, w6, w16, w4, w5]), (0, [w8, w13, w6, w11, w4, w18]), (0, [w19, w8, w13, w3, w12, w10]), (0, [w8, w20, w21, w11, w4, w5]), (0, [w8, w13, w20, w3, w12, w10]), (0, [w13, w1, w25, w3, w4, w15]), (0, [w8, w13, w11, w4, w34, w10]), (0, [w38, w13, w1, w11, w4, w15]), (0, [w38, w8, w11, w4, w15, w24]), (0, [w38, w8, w11, w4, w15, w10]), (0, [w38, w8, w30, w3, w12, w5]), (0, [w38, w8, w13, w3, w12, w40]), (0, [w13, w1, w25, w3, w4, w5]), (0, [w8, w55, w56, w3, w12, w10]), (0, [w51, w55, w1, w11, w4, w15]), (0, [w68, w56, w1, w11, w4, w15])], [(0, [w19, w8, w13, w11, w4, w10]), (0, [w20, w1, w2, w3, w4, w15]), (0, [w8, w13, w20, w11, w4, w10]), (0, [w13, w29, w25, w3, w4, w5]), (0, [w8, w30, w25, w3, w4, w5]), (0, [w13, w1, w25, w3, w4, w34]), (0, [w38, w13, w29, w11, w4, w5]), (0, [w38, w8, w30, w11, w4, w5]), (0, [w38, w8, w13, w11, w4, w40]), (0, [w8, w55, w56, w11, w4, w10]), (0, [w8, w21, w45, w3, w4, w57]), (0, [w13, w1, w45, w3, w7, w44]), (0, [w68, w51, w1, w11, w7, w15]), (0, [w51, w8, w3, w12, w57, w24])], [(0, [w8, w0, w2, w3, w4, w10]), (0, [w8, w13, w14, w3, w4, w10]), (0, [w8, w13, w2, w17, w4, w10]), (0, [w8, w2, w21, w3, w4, w22]), (0, [w13, w1, w25, w3, w12, w5]), (0, [w13, w1, w2, w3, w7, w34]), (0, [w38, w13, w1, w11, w12, w5]), (0, [w38, w1, w2, w3, w7, w15]), (0, [w13, w1, w47, w3, w4, w5]), (0, [w50, w1, w45, w3, w4, w5]), (0, [w13, w1, w45, w54, w4, w5]), (0, [w13, w29, w43, w3, w4, w46]), (0, [w8, w30, w43, w3, w4, w46]), (0, [w67, w8, w13, w3, w12, w10]), (0, [w68, w8, w59, w3, w12, w10]), (0, [w68, w8, w13, w61, w12, w10]), (0, [w51, w8, w11, w4, w57, w24])], [(0, [w13, w1, w25, w11, w4, w5]), (0, [w8, w6, w25, w3, w12, w15]), (0, [w38, w8, w6, w11, w12, w15]), (0, [w67, w8, w13, w11, w4, w10]), (0, [w68, w8, w59, w11, w4, w10]), (0, [w68, w8, w13, w70, w4, w10]), (0, [w68, w8, w3, w12, w58, w24])], [(0, [w8, w6, w25, w11, w4, w15]), (0, [w8, w6, w3, w12, w34, w15]), (0, [w8, w6, w3, w12, w15, w22]), (0, [w49, w8, w13, w3, w12, w10]), (0, [w51, w8, w50, w3, w12, w10]), (0, [w51, w8, w13, w54, w12, w10]), (0, [w55, w1, w45, w3, w4, w15]), (0, [w59, w1, w43, w3, w4, w5]), (0, [w13, w1, w60, w3, w4, w5]), (0, [w13, w1, w43, w61, w4, w5]), (0, [w8, w6, w3, w12, w57, w58]), (0, [w68, w8, w11, w4, w58, w24])], [(0, [w19, w13, w1, w11, w4, w5]), (0, [w19, w8, w6, w3, w12, w15]), (0, [w13, w20, w1, w11, w4, w5]), (0, [w8, w20, w6, w3, w12, w15]), (0, [w8, w6, w11, w4, w34, w15]), (0, [w38, w8, w21, w3, w12, w15]), (0, [w8, w6, w11, w4, w15, w22]), (0, [w49, w8, w13, w11, w4, w10]), (0, [w51, w8, w50, w11, w4, w10]), (0, [w51, w8, w13, w53, w4, w10]), (0, [w55, w56, w1, w11, w4, w5]), (0, [w8, w6, w11, w4, w57, w58])], [(0, [w0, w1, w2, w3, w4, w5]), (0, [w13, w1, w14, w3, w4, w5]), (0, [w13, w1, w2, w17, w4, w5]), (0, [w19, w8, w6, w11, w4, w15]), (0, [w8, w20, w6, w11, w4, w15]), (0, [w13, w1, w25, w3, w7, w5]), (0, [w8, w21, w25, w3, w4, w15]), (0, [w38, w13, w1, w11, w7, w5]), (0, [w38, w8, w21, w11, w4, w15]), (0, [w38, w8, w13, w3, w12, w24]), (0, [w38, w8, w37, w3, w12, w15]), (0, [w51, w8, w55, w3, w12, w24]), (0, [w68, w8, w56, w3, w12, w24]), (0, [w68, w51, w8, w3, w12, w41])]],
   [[(0, [w13, w6, w62, w11, w7, w44])], [], [(0, [w13, w6, w64, w11, w7, w46])], [], [(0, [w13, w6, w3, w11, w7, w34]), (0, [w38, w6, w3, w11, w7, w15]), (0, [w51, w6, w64, w11, w7, w15]), (0, [w68, w6, w62, w11, w7, w15])], [(0, [w6, w2, w3, w35, w7, w15]), (0, [w6, w2, w64, w62, w7, w15])], [], [], [], [(0, [w13, w6, w35, w11, w7, w5])], []],
   [[(0, [w38, w13, w1, w3, w12, w10])], [(0, [w13, w1, w25, w3, w4, w10]), (0, [w38, w13, w1, w11, w4, w10])], [], [(0, [w38, w13, w3, w7, w12, w10]), (0, [w13, w1, w25, w3, w4, w46])], [], [], [], [], [(0, [w13, w6, w3, w7, w12, w34]), (0, [w38, w6, w3, w7, w12, w15])], [], []],
   [[(0, [w8, w13, w6, w2, w35, w31])], [(0, [w51, w13, w1, w43, w3, w31])], [(0, [w38, w13, w23, w3, w7, w5]), (0, [w51, w55, w23, w3, w7, w5]), (0, [w68, w56, w23, w3, w7, w5]), (0, [w68, w8, w13, w6, w65, w31])], [(0, [w8, w13, w6, w45, w64, w31])], [(0, [w13, w6, w43, w3, w7, w34]), (0, [w51, w13, w23, w3, w7, w44]), (0, [w68, w51, w13, w1, w11, w31])], [(0, [w38, w13, w1, w2, w3, w31]), (0, [w51, w13, w1, w2, w64, w31]), (0, [w68, w13, w1, w2, w62, w31]), (0, [w68, w51, w8, w13, w11, w72])], [(0, [w51, w8, w13, w6, w63, w31]), (0, [w68, w13, w23, w3, w7, w46]), (0, [w68, w51, w8, w3, w71, w15])], [(0, [w8, w13, w6, w43, w62, w31])], [(0, [w68, w13, w1, w45, w3, w31]), (0, [w68, w51, w23, w3, w7, w15])], [], [(0, [w8, w13, w6, w25, w3, w31]), (0, [w38, w8, w13, w6, w11, w31])]],
   [[], [], [], [], [], [], [], [], [], [], []],
   [[(0, [w38, w8, w13, w11, w28, w10]), (0, [w55, w2, w21, w3, w7, w46]), (0, [w13, w6, w43, w3, w32, w46]), (0, [w8, w13, w6, w43, w33, w46]), (0, [w59, w6, w2, w3, w7, w44]), (0, [w13, w6, w2, w61, w7, w44]), (0, [w13, w6, w2, w3, w7, w66]), (0, [w68, w2, w3, w7, w58, w24]), (0, [w68, w51, w8, w13, w10, w42])], [(0, [w6, w2, w3, w7, w34, w15]), (0, [w6, w2, w3, w7, w15, w22]), (0, [w38, w8, w13, w3, w39, w10]), (0, [w38, w8, w13, w2, w33, w10]), (0, [w51, w13, w1, w43, w5, w33]), (0, [w68, w2, w30, w3, w7, w46]), (0, [w6, w2, w3, w7, w57, w58])], [(0, [w19, w6, w2, w3, w7, w15]), (0, [w20, w6, w2, w3, w7, w15]), (0, [w13, w6, w25, w3, w7, w34]), (0, [w13, w2, w21, w3, w7, w34]), (0, [w38, w8, w1, w11, w4, w15]), (0, [w38, w2, w21, w3, w7, w15])], [(0, [w13, w37, w2, w3, w7, w34]), (0, [w38, w37, w2, w3, w7, w15]), (0, [w68, w51, w2, w3, w7, w41])], [(0, [w13, w1, w25, w3, w28, w5]), (0, [w38, w13, w1, w11, w28, w5]), (0, [w13, w6, w2, w3, w7, w48]), (0, [w50, w6, w2, w3, w7, w46]), (0, [w13, w6, w2, w54, w7, w46]), (0, [w56, w6, w2, w3, w7, w57]), (0, [w51, w2, w21, w3, w7, w57]), (0, [w67, w6, w2, w3, w7, w15]), (0, [w68, w6, w2, w3, w7, w69]), (0, [w68, w6, w2, w61, w7, w15]), (0, [w68, w51, w13, w1, w5, w42])], [(0, [w38, w13, w1, w3, w39, w5]), (0, [w38, w13, w1, w2, w5, w33]), (0, [w38, w8, w6, w11, w28, w15]), (0, [w13, w6, w45, w3, w32, w44]), (0, [w8, w13, w6, w45, w33, w44]), (0, [w68, w51, w6, w11, w32, w15]), (0, [w68, w51, w8, w6, w15, w42])], [(0, [w13, w6, w2, w3, w32, w34]), (0, [w8, w13, w6, w2, w33, w34]), (0, [w38, w6, w2, w3, w32, w15]), (0, [w38, w8, w6, w3, w39, w15]), (0, [w38, w8, w6, w2, w33, w15]), (0, [w49, w6, w2, w3, w7, w15]), (0, [w51, w6, w2, w3, w7, w52]), (0, [w51, w6, w2, w54, w7, w15]), (0, [w55, w6, w2, w3, w7, w58]), (0, [w68, w2, w21, w3, w7, w58])], [(0, [w0, w6, w2, w3, w7, w5]), (0, [w13, w6, w2, w17, w7, w5]), (0, [w13, w6, w2, w3, w7, w18]), (0, [w20, w2, w21, w3, w7, w5]), (0, [w13, w2, w3, w7, w34, w10]), (0, [w38, w2, w3, w7, w15, w24]), (0, [w38, w2, w3, w7, w15, w10])], [(0, [w13, w6, w2, w3, w7, w22]), (0, [w38, w2, w30, w3, w7, w5]), (0, [w38, w13, w2, w3, w7, w40]), (0, [w13, w6, w2, w3, w7, w34]), (0, [w68, w13, w1, w45, w5, w33])], [(0, [w56, w2, w21, w3, w7, w44]), (0, [w51, w2, w3, w7, w57, w24])], [(0, [w13, w6, w25, w3, w32, w5]), (0, [w8, w13, w6, w25, w5, w33]), (0, [w38, w13, w6, w11, w32, w5]), (0, [w38, w8, w13, w6, w5, w42]), (0, [w51, w2, w30, w3, w7, w44])]],
   [[(0, [w13, w1, w25, w3, w5, w27]), (0, [w13, w1, w35, w11, w4, w5]), (0, [w8, w6, w3, w35, w12, w15]), (0, [w38, w13, w1, w11, w5, w27]), (0, [w8, w6, w64, w62, w12, w15]), (0, [w8, w13, w6, w65, w27, w44]), (0, [w68, w8, w13, w65, w10, w36])], [(0, [w13, w1, w2, w35, w5, w27]), (0, [w8, w6, w35, w11, w4, w15]), (0, [w8, w13, w6, w11, w27, w34]), (0, [w38, w13, w1, w11, w5, w36]), (0, [w38, w8, w6, w11, w27, w15])], [(0, [w8, w6, w2, w35, w27, w15]), (0, [w13, w1, w11, w26, w4, w5]), (0, [w38, w8, w6, w11, w15, w36]), (0, [w13, w1, w63, w65, w4, w5])], [(0, [w8, w6, w11, w26, w4, w15]), (0, [w13, w1, w64, w65, w4, w5]), (0, [w68, w13, w1, w65, w5, w27]), (0, [w8, w6, w63, w65, w4, w15])], [(0, [w8, w13, w6, w35, w5, w36]), (0, [w13, w1, w45, w64, w5, w27]), (0, [w68, w13, w1, w65, w5, w36]), (0, [w51, w8, w13, w63, w10, w36])], [(0, [w8, w13, w6, w26, w5, w27]), (0, [w38, w8, w13, w3, w10, w36]), (0, [w51, w8, w13, w64, w10, w36]), (0, [w68, w8, w13, w62, w10, w36]), (0, [w68, w8, w6, w65, w15, w36])], [(0, [w8, w13, w3, w35, w12, w10]), (0, [w8, w13, w6, w26, w5, w36]), (0, [w8, w13, w6, w63, w27, w46]), (0, [w8, w13, w64, w62, w12, w10])], [(0, [w8, w13, w35, w11, w4, w10]), (0, [w38, w8, w13, w11, w27, w10]), (0, [w13, w1, w62, w63, w4, w5]), (0, [w51, w13, w1, w63, w5, w27])], [(0, [w8, w13, w2, w35, w27, w10]), (0, [w38, w8, w13, w11, w10, w36]), (0, [w13, w1, w43, w62, w5, w27]), (0, [w51, w13, w1, w63, w5, w36])], [(0, [w8, w13, w11, w26, w4, w10]), (0, [w51, w8, w6, w63, w15, w36]), (0, [w8, w13, w63, w65, w4, w10])], [(0, [w13, w1, w3, w26, w4, w5]), (0, [w38, w8, w6, w3, w15, w36]), (0, [w51, w8, w6, w64, w15, w36]), (0, [w68, w8, w6, w62, w15, w36])]],
   [[], [], [], [], [], [], [(0, [w13, w6, w45, w3, w7, w34])], [], [], [], []],
   [[], [(0, [w8, w56, w23, w3, w4, w44])], [], [(0, [w8, w55, w23, w3, w4, w46])], [], [(0, [w8, w13, w23, w3, w4, w34]), (0, [w38, w8, w23, w3, w4, w15]), (0, [w13, w1, w25, w3, w4, w44])], [], [(0, [w51, w8, w23, w3, w4, w57])], [], [(0, [w68, w8, w23, w3, w4, w58])], [(0, [w8, w20, w23, w3, w4, w5])]],
   [[], [], [], [], [], [], [], [], [], [], []]]
def T5 : Tab := (10, 11, c5_0)
def c6_0 : List (List (List Entry)) :=
  [[[(0, [w38, w8, w13, w6, w11, w7, w5]), (0, [w38, w8, w13, w6, w3, w5, w36]), (0, [w68, w38, w8, w6, w11, w4, w15]), (0, [w51, w8, w13, w6, w64, w5, w36]), (0, [w68, w8, w13, w6, w62, w5, w36])], [(0, [w13, w56, w6, w2, w3, w7, w44]), (0, [w51, w13, w2, w21, w3, w7, w44]), (0, [w68, w51, w8, w13, w11, w28, w10])], [(0, [w8, w6, w2, w3, w35, w4, w15]), (0, [w38, w8, w13, w2, w3, w4, w24]), (0, [w38, w8, w6, w2, w3, w27, w15]), (0, [w51, w8, w55, w2, w3, w4, w24]), (0, [w8, w6, w2, w64, w62, w4, w15]), (0, [w51, w8, w6, w2, w64, w27, w15]), (0, [w51, w13, w6, w3, w7, w12, w44]), (0, [w68, w8, w56, w2, w3, w4, w24]), (0, [w68, w8, w6, w2, w62, w27, w15])], [(0, [w38, w13, w1, w2, w3, w28, w5]), (0, [w68, w51, w13, w1, w3, w39, w5]), (0, [w68, w51, w13, w1, w2, w5, w33])], [(0, [w8, w13, w2, w3, w4, w34, w10]), (0, [w38, w8, w13, w6, w11, w5, w36]), (0, [w68, w8, w6, w3, w12, w15, w58])], [(0, [w68, w77, w6, w2, w3, w7, w15])], [(0, [w8, w13, w6, w3, w63, w4, w46]), (0, [w68, w8, w6, w3, w12, w46, w15])], [(0, [w8, w13, w6, w45, w3, w28, w44])], [(0, [w38, w8, w13, w2, w11, w4, w10]), (0, [w51, w8, w13, w23, w3, w4, w44]), (0, [w68, w13, w1, w3, w65, w4, w5]), (0, [w51, w8, w6, w11, w4, w15, w57])], [], [(0, [w51, w8, w6, w11, w4, w44, w15])], [], [(0, [w49, w8, w6, w2, w3, w4, w15]), (0, [w51, w8, w6, w2, w3, w4, w52]), (0, [w51, w8, w6, w73, w3, w4, w15]), (0, [w51, w8, w6, w2, w54, w4, w15]), (0, [w68, w13, w1, w11, w65, w4, w5])], [(0, [w19, w13, w6, w2, w3, w7, w5]), (0, [w38, w13, w2, w3, w7, w5, w10]), (0, [w68, w8, w13, w6, w45, w3, w31]), (0, [w68, w51, w8, w1, w11, w4, w15])]],
   [[], [(0, [w38, w13, w2, w3, w4, w7, w10]), (0, [w8, w13, w6, w47, w3, w4, w5]), (0, [w8, w50, w6, w45, w3, w4, w5]), (0, [w8, w13, w6, w45, w54, w4, w5]), (0, [w8, w13, w6, w45, w3, w4, w74]), (0, [w13, w1, w43, w25, w3, w4, w5]), (0, [w51, w13, w1, w43, w11, w4, w5]), (0, [w8, w13, w6, w3, w65, w4, w44])], [(0, [w8, w13, w6, w25, w3, w28, w5]), (0, [w38, w8, w13, w6, w2, w3, w31]), (0, [w75, w13, w6, w2, w3, w7, w46]), (0, [w51, w8, w13, w6, w2, w64, w31]), (0, [w68, w8, w13, w6, w2, w62, w31])], [(0, [w51, w8, w2, w3, w4, w57, w24])], [], [(0, [w75, w51, w8, w13, w3, w12, w10]), (0, [w8, w13, w6, w45, w64, w5, w27])], [(0, [w13, w6, w2, w3, w64, w7, w46])], [(0, [w19, w8, w13, w6, w3, w12, w5]), (0, [w38, w8, w13, w3, w12, w5, w10]), (0, [w75, w51, w13, w1, w11, w4, w5]), (0, [w8, w55, w6, w2, w3, w4, w58]), (0, [w51, w13, w1, w2, w3, w7, w44]), (0, [w68, w8, w2, w21, w3, w4, w58]), (0, [w68, w13, w29, w2, w3, w4, w46]), (0, [w68, w8, w2, w30, w3, w4, w46])], [(1, [w13, w1, w25, w3, w4, w5]), (0, [w38, w13, w6, w2, w3, w7, w44]), (0, [w13, w6, w2, w3, w7, w44, w34])], [(0, [w38, w13, w1, w2, w3, w4, w34]), (0, [w51, w13, w1, w43, w3, w4, w15]), (0, [w51, w8, w13, w3, w64, w12, w10]), (0, [w68, w8, w13, w3, w62, w12, w10])], [(0, [w51, w13, w6, w2, w3, w32, w44]), (0, [w51, w8, w13, w6, w2, w33, w44])], [(0, [w38, w13, w1, w3, w11, w4, w5]), (0, [w51, w13, w1, w25, w3, w4, w5]), (0, [w51, w13, w1, w64, w11, w4, w5]), (0, [w68, w8, w6, w45, w11, w4, w15]), (0, [w68, w13, w1, w62, w11, w4, w5]), (0, [w68, w51, w13, w1, w11, w5, w27]), (0, [w51, w8, w6, w11, w63, w4, w15])], [], [(0, [w8, w13, w20, w6, w11, w4, w5]), (0, [w38, w8, w13, w21, w11, w4, w5]), (0, [w8, w55, w56, w6, w11, w4, w5]), (0, [w51, w8, w55, w21, w11, w4, w5]), (0, [w51, w8, w13, w43, w3, w12, w10]), (0, [w68, w77, w8, w6, w3, w12, w15]), (0, [w68, w8, w56, w21, w11, w4, w5])]],
   [[(0, [w38, w8, w6, w2, w11, w4, w15]), (0, [w8, w13, w6, w11, w26, w4, w5]), (0, [w8, w13, w6, w63, w65, w4, w5])], [], [(0, [w38, w8, w13, w6, w3, w12, w10]), (0, [w51, w13, w1, w43, w3, w7, w5])], [(0, [w38, w13, w6, w25, w3, w7, w5]), (0, [w38, w13, w6, w43, w3, w7, w5]), (0, [w75, w51, w6, w2, w3, w7, w15])], [(0, [w19, w13, w1, w2, w3, w4, w5]), (0, [w38, w13, w6, w1, w11, w4, w5]), (0, [w8, w13, w6, w62, w11, w4, w44]), (0, [w51, w8, w13, w6, w11, w27, w44])], [(0, [w38, w8, w13, w1, w11, w4, w5]), (0, [w38, w6, w2, w3, w7, w5, w15]), (0, [w51, w13, w6, w43, w3, w32, w5]), (0, [w51, w8, w13, w6, w43, w5, w33])], [(0, [w68, w13, w1, w45, w3, w12, w5])], [(0, [w51, w6, w2, w3, w64, w7, w15]), (0, [w68, w6, w2, w3, w62, w7, w15]), (0, [w68, w51, w8, w6, w11, w28, w15])], [(0, [w8, w13, w20, w2, w3, w4, w10]), (0, [w8, w13, w6, w25, w3, w4, w34]), (0, [w8, w13, w6, w2, w35, w5, w27]), (0, [w8, w6, w2, w3, w4, w15, w22]), (0, [w38, w8, w37, w2, w3, w4, w15]), (0, [w8, w13, w6, w43, w3, w4, w34]), (0, [w8, w55, w56, w2, w3, w4, w10]), (0, [w8, w6, w2, w3, w4, w57, w58]), (0, [w68, w51, w29, w2, w3, w4, w15]), (0, [w68, w51, w8, w2, w3, w4, w41])], [(0, [w38, w8, w13, w3, w4, w12, w10])], [(0, [w8, w13, w6, w3, w26, w4, w5]), (0, [w8, w6, w2, w3, w4, w34, w15]), (0, [w68, w13, w1, w45, w3, w4, w44]), (0, [w68, w13, w1, w45, w3, w4, w10])], [(0, [w67, w13, w6, w2, w3, w7, w5]), (0, [w68, w59, w6, w2, w3, w7, w5]), (0, [w68, w13, w6, w2, w61, w7, w5]), (0, [w68, w13, w6, w2, w3, w7, w76])], [], []],
   [[(0, [w68, w13, w6, w45, w3, w7, w46])], [(0, [w38, w8, w6, w2, w3, w7, w15]), (0, [w13, w56, w1, w43, w3, w4, w5]), (0, [w51, w8, w6, w3, w64, w12, w15]), (0, [w68, w8, w6, w3, w62, w12, w15]), (0, [w68, w51, w8, w13, w3, w12, w24])], [], [(0, [w68, w51, w13, w1, w11, w4, w15])], [], [(0, [w68, w13, w1, w25, w3, w4, w5]), (0, [w51, w8, w6, w43, w3, w12, w15]), (0, [w67, w8, w13, w6, w3, w12, w5]), (0, [w68, w8, w59, w6, w3, w12, w5]), (0, [w68, w8, w13, w6, w61, w12, w5]), (0, [w68, w8, w13, w6, w3, w12, w76])], [], [(0, [w38, w6, w2, w3, w4, w7, w15]), (0, [w68, w8, w13, w11, w4, w46, w10]), (0, [w68, w51, w8, w13, w11, w12, w10])], [], [(0, [w38, w13, w1, w2, w3, w12, w5])], [], [(0, [w75, w51, w8, w6, w3, w12, w15]), (0, [w8, w55, w6, w45, w3, w4, w15]), (0, [w68, w8, w21, w45, w3, w4, w15]), (0, [w68, w13, w29, w45, w3, w4, w5]), (0, [w68, w8, w30, w45, w3, w4, w5])], [(0, [w68, w13, w6, w2, w3, w7, w58]), (0, [w68, w13, w37, w2, w3, w7, w46])], [(0, [w38, w13, w1, w2, w3, w4, w10]), (0, [w38, w8, w6, w3, w12, w5, w15]), (0, [w38, w13, w1, w2, w3, w4, w44]), (0, [w8, w55, w2, w21, w3, w4, w46]), (0, [w8, w13, w6, w62, w63, w4, w5]), (0, [w51, w8, w13, w6, w63, w5, w27])]],
   [[(0, [w8, w20, w6, w2, w3, w4, w15]), (0, [w38, w8, w2, w21, w3, w4, w15]), (0, [w38, w13, w29, w2, w3, w4, w5]), (0, [w38, w8, w2, w30, w3, w4, w5]), (0, [w38, w8, w13, w2, w3, w4, w40]), (0, [w68, w77, w8, w13, w11, w4, w10]), (0, [w68, w51, w13, w1, w11, w5, w36]), (0, [w68, w51, w13, w3, w7, w12, w10])], [(0, [w38, w8, w6, w3, w4, w12, w15])], [(0, [w67, w13, w1, w2, w3, w4, w5]), (0, [w68, w59, w1, w2, w3, w4, w5]), (0, [w68, w13, w1, w78, w3, w4, w5]), (0, [w68, w13, w1, w2, w61, w4, w5])], [(1, [w38, w8, w13, w3, w12, w10]), (0, [w38, w13, w6, w2, w3, w7, w46]), (0, [w13, w6, w2, w3, w7, w46, w34])], [(0, [w8, w13, w6, w2, w3, w27, w34])], [(1, [w38, w13, w1, w11, w4, w5])], [(0, [w51, w38, w8, w13, w3, w12, w10]), (0, [w68, w51, w8, w11, w4, w15, w24])], [], [(0, [w38, w13, w1, w25, w3, w4, w5]), (0, [w8, w13, w6, w25, w3, w12, w5]), (0, [w38, w13, w1, w43, w3, w4, w5]), (0, [w51, w38, w13, w1, w11, w4, w5]), (0, [w68, w51, w8, w11, w4, w15, w10])], [(0, [w49, w13, w6, w2, w3, w7, w5]), (0, [w51, w50, w6, w2, w3, w7, w5]), (0, [w51, w13, w6, w2, w54, w7, w5]), (0, [w51, w13, w6, w2, w3, w7, w74]), (0, [w51, w13, w6, w3, w11, w7, w44])], [(0, [w68, w51, w13, w1, w11, w7, w5])], [], [(0, [w8, w13, w6, w25, w3, w4, w10]), (0, [w8, w13, w6, w25, w3, w4, w44])], [(0, [w13, w6, w2, w3, w35, w7, w5]), (0, [w38, w8, w13, w6, w11, w28, w5]), (0, [w13, w6, w2, w64, w62, w7, w5]), (0, [w68, w51, w37, w2, w3, w7, w15]), (0, [w68, w51, w13, w6, w11, w32, w5]), (0, [w68, w51, w8, w13, w6, w5, w42])]],
   [[], [(1, [w38, w6, w2, w3, w7, w15]), (0, [w13, w1, w45, w3, w64, w4, w5]), (0, [w68, w13, w1, w45, w3, w5, w27])], [(0, [w51, w13, w2, w3, w7, w44, w10])], [(0, [w49, w8, w13, w6, w3, w12, w5]), (0, [w51, w8, w50, w6, w3, w12, w5]), (0, [w51, w8, w13, w6, w54, w12, w5]), (0, [w51, w8, w13, w6, w3, w12, w74]), (0, [w8, w55, w21, w45, w3, w4, w5]), (0, [w68, w8, w13, w11, w65, w4, w10])], [(0, [w51, w38, w6, w2, w3, w7, w15]), (0, [w13, w55, w6, w2, w3, w7, w46]), (0, [w68, w13, w2, w21, w3, w7, w46])], [(0, [w13, w1, w2, w25, w3, w4, w5]), (0, [w13, w1, w43, w45, w3, w4, w5]), (0, [w13, w1, w45, w25, w3, w4, w5]), (0, [w68, w13, w1, w45, w3, w4, w46]), (0, [w68, w13, w6, w3, w7, w12, w46])], [(0, [w38, w8, w1, w2, w3, w4, w15])], [(0, [w8, w13, w6, w3, w35, w12, w5]), (0, [w51, w8, w13, w55, w3, w12, w10]), (0, [w8, w13, w6, w64, w62, w12, w5]), (0, [w68, w8, w13, w56, w3, w12, w10]), (0, [w68, w51, w8, w37, w3, w12, w15])], [(0, [w38, w8, w13, w2, w3, w28, w10]), (0, [w68, w51, w8, w13, w3, w39, w10]), (0, [w68, w51, w8, w13, w2, w33, w10])], [(0, [w51, w13, w55, w1, w11, w4, w5]), (0, [w8, w59, w6, w2, w3, w4, w44]), (0, [w8, w13, w6, w78, w3, w4, w44]), (0, [w8, w13, w6, w2, w61, w4, w44]), (0, [w8, w13, w6, w2, w3, w4, w66]), (0, [w68, w13, w56, w1, w11, w4, w5])], [], [(0, [w75, w13, w1, w45, w3, w4, w5]), (0, [w68, w8, w13, w23, w3, w4, w46]), (0, [w68, w8, w6, w11, w4, w15, w58])], [(0, [w68, w51, w13, w1, w2, w3, w31])], [(0, [w8, w13, w6, w43, w3, w27, w46]), (0, [w68, w8, w6, w11, w4, w46, w15]), (0, [w68, w51, w8, w6, w11, w12, w15])]],
   [[(0, [w19, w8, w13, w6, w11, w4, w5]), (0, [w38, w8, w13, w11, w4, w5, w10]), (0, [w68, w38, w8, w13, w3, w12, w10]), (0, [w49, w13, w1, w2, w3, w4, w5]), (0, [w51, w50, w1, w2, w3, w4, w5]), (0, [w51, w13, w1, w73, w3, w4, w5]), (0, [w51, w13, w1, w2, w54, w4, w5])], [(0, [w51, w13, w1, w43, w3, w28, w5])], [(0, [w38, w8, w13, w3, w11, w4, w10]), (0, [w68, w38, w13, w1, w11, w4, w5]), (0, [w51, w8, w13, w64, w11, w4, w10]), (0, [w68, w8, w13, w62, w11, w4, w10]), (0, [w68, w51, w8, w13, w11, w27, w10]), (0, [w51, w8, w13, w6, w63, w5, w36])], [], [(0, [w13, w1, w2, w3, w35, w4, w5]), (0, [w38, w13, w1, w2, w3, w5, w27]), (0, [w8, w59, w6, w43, w3, w4, w5]), (0, [w8, w13, w6, w60, w3, w4, w5]), (0, [w8, w13, w6, w43, w61, w4, w5]), (0, [w8, w13, w6, w43, w3, w4, w76]), (0, [w13, w1, w2, w64, w62, w4, w5]), (0, [w51, w13, w1, w2, w64, w5, w27]), (0, [w68, w13, w1, w2, w62, w5, w27])], [(0, [w38, w13, w6, w2, w3, w7, w15]), (0, [w38, w13, w37, w2, w3, w7, w5]), (0, [w51, w55, w6, w2, w3, w7, w15]), (0, [w68, w56, w6, w2, w3, w7, w15]), (0, [w68, w51, w2, w21, w3, w7, w15]), (0, [w68, w51, w2, w30, w3, w7, w5]), (0, [w68, w51, w13, w2, w3, w7, w40])], [(0, [w8, w20, w2, w21, w3, w4, w5]), (0, [w51, w8, w13, w43, w11, w4, w10]), (0, [w68, w77, w8, w6, w11, w4, w15]), (0, [w68, w51, w6, w3, w7, w12, w15]), (0, [w68, w8, w2, w3, w4, w58, w24])], [(0, [w13, w6, w2, w3, w7, w5, w34]), (0, [w38, w13, w6, w45, w3, w7, w5]), (0, [w13, w6, w2, w3, w7, w44, w46])], [(0, [w38, w13, w1, w2, w3, w4, w46]), (0, [w8, w13, w6, w45, w3, w27, w44])], [(1, [w38, w8, w6, w3, w12, w15])], [(0, [w8, w13, w6, w2, w3, w4, w22]), (0, [w8, w13, w37, w2, w3, w4, w34]), (0, [w51, w8, w13, w3, w12, w44, w10]), (0, [w68, w13, w1, w2, w3, w7, w46])], [], [(0, [w8, w13, w6, w2, w3, w4, w34]), (0, [w8, w13, w6, w45, w3, w4, w34]), (0, [w51, w38, w8, w6, w3, w12, w15]), (0, [w75, w51, w8, w13, w11, w4, w10]), (0, [w68, w51, w13, w1, w3, w12, w10]), (0, [w68, w51, w8, w23, w3, w4, w15])], [(0, [w68, w13, w6, w2, w3, w32, w46]), (0, [w68, w8, w13, w6, w2, w33, w46])]],
   [[(0, [w38, w8, w6, w2, w3, w28, w15]), (0, [w51, w8, w13, w6, w43, w3, w31]), (0, [w77, w13, w6, w2, w3, w7, w44]), (0, [w68, w51, w6, w2, w3, w32, w15]), (0, [w68, w51, w8, w6, w3, w39, w15]), (0, [w68, w51, w8, w6, w2, w33, w15])], [(0, [w8, w13, w6, w3, w12, w5, w34]), (0, [w8, w13, w6, w3, w12, w44, w46])], [], [(0, [w8, w13, w6, w25, w3, w5, w27]), (0, [w8, w13, w6, w2, w3, w7, w34])], [], [(0, [w38, w8, w13, w6, w11, w12, w5]), (0, [w8, w13, w6, w43, w3, w4, w58]), (0, [w8, w13, w37, w43, w3, w4, w46])], [(0, [w51, w13, w6, w43, w3, w7, w44]), (0, [w51, w6, w2, w3, w7, w15, w57])], [(0, [w8, w13, w6, w25, w3, w4, w46]), (0, [w8, w13, w6, w64, w11, w4, w46]), (0, [w68, w13, w1, w45, w3, w4, w15]), (0, [w68, w8, w13, w6, w11, w27, w46])], [(0, [w51, w6, w2, w3, w7, w44, w15])], [(0, [w19, w8, w13, w2, w3, w4, w10]), (0, [w13, w6, w2, w3, w4, w7, w34]), (0, [w38, w8, w13, w6, w11, w4, w10]), (0, [w51, w13, w1, w3, w63, w4, w5]), (0, [w68, w8, w6, w11, w65, w4, w15])], [], [(0, [w8, w13, w6, w2, w62, w27, w44]), (0, [w68, w8, w13, w45, w3, w12, w10]), (0, [w68, w51, w1, w2, w3, w7, w15])], [(0, [w68, w38, w6, w2, w3, w7, w15])], [(0, [w38, w8, w13, w6, w3, w12, w15]), (0, [w38, w8, w13, w37, w3, w12, w5]), (0, [w51, w8, w55, w6, w3, w12, w15]), (0, [w68, w8, w56, w6, w3, w12, w15]), (0, [w68, w13, w1, w45, w11, w4, w5]), (0, [w51, w13, w1, w11, w63, w4, w5]), (0, [w68, w51, w8, w21, w3, w12, w15]), (0, [w68, w51, w8, w30, w3, w12, w5]), (0, [w68, w51, w8, w13, w3, w12, w40])]],
   [[(0, [w38, w8, w13, w2, w3, w12, w10]), (0, [w8, w13, w6, w45, w3, w4, w57]), (0, [w8, w13, w37, w45, w3, w4, w44]), (0, [w68, w13, w1, w45, w3, w7, w5]), (0, [w51, w8, w6, w3, w12, w15, w57])], [], [(0, [w8, w13, w2, w21, w3, w4, w34]), (0, [w38, w13, w1, w2, w11, w4, w5]), (0, [w51, w8, w6, w3, w12, w44, w15])], [(0, [w8, w13, w6, w3, w4, w12, w34]), (0, [w68, w13, w6, w45, w3, w32, w5]), (0, [w68, w8, w13, w6, w45, w5, w33])], [(0, [w38, w8, w13, w23, w3, w4, w5]), (0, [w75, w51, w8, w6, w11, w4, w15]), (0, [w51, w8, w55, w23, w3, w4, w5]), (0, [w68, w8, w56, w23, w3, w4, w5])], [], [(0, [w38, w8, w6, w11, w4, w5, w15]), (0, [w68, w38, w8, w6, w3, w12, w15]), (0, [w8, w13, w6, w43, w62, w5, w27])], [], [(0, [w38, w8, w6, w3, w11, w4, w15]), (0, [w51, w8, w6, w64, w11, w4, w15]), (0, [w68, w8, w6, w62, w11, w4, w15]), (0, [w68, w51, w8, w13, w11, w4, w24]), (0, [w68, w51, w8, w6, w11, w27, w15])], [(0, [w68, w51, w13, w1, w11, w28, w5])], [(0, [w38, w13, w1, w2, w3, w4, w15]), (0, [w51, w55, w1, w2, w3, w4, w15]), (0, [w68, w56, w1, w2, w3, w4, w15])], [(0, [w13, w20, w6, w2, w3, w7, w5]), (0, [w38, w13, w2, w21, w3, w7, w5]), (0, [w55, w56, w6, w2, w3, w7, w5]), (0, [w51, w55, w2, w21, w3, w7, w5]), (0, [w68, w56, w2, w21, w3, w7, w5])], [(0, [w38, w13, w6, w3, w7, w12, w5]), (0, [w38, w13, w1, w45, w3, w4, w5]), (0, [w8, w13, w6, w43, w3, w7, w46]), (0, [w51, w8, w6, w43, w11, w4, w15]), (0, [w67, w8, w13, w6, w11, w4, w5]), (0, [w68, w8, w59, w6, w11, w4, w5]), (0, [w68, w8, w13, w6, w70, w4, w5]), (0, [w68, w8, w13, w6, w11, w4, w76])], []],
   [[], [(0, [w19, w8, w6, w2, w3, w4, w15]), (0, [w8, w13, w6, w25, w11, w4, w5]), (0, [w38, w8, w2, w3, w4, w15, w10]), (0, [w68, w51, w8, w13, w3, w10, w36])], [(0, [w13, w6, w2, w3, w62, w7, w44])], [(1, [w13, w6, w2, w3, w7, w34]), (0, [w38, w13, w1, w2, w3, w7, w5]), (0, [w8, w56, w6, w2, w3, w4, w57]), (0, [w51, w8, w2, w21, w3, w4, w57]), (0, [w51, w13, w29, w2, w3, w4, w44]), (0, [w51, w8, w2, w30, w3, w4, w44]), (0, [w68, w8, w6, w45, w3, w12, w15])], [], [(0, [w8, w13, w20, w6, w3, w12, w5]), (0, [w38, w8, w13, w21, w3, w12, w5]), (0, [w8, w55, w56, w6, w3, w12, w5]), (0, [w51, w8, w55, w21, w3, w12, w5]), (0, [w68, w8, w56, w21, w3, w12, w5]), (0, [w68, w51, w8, w13, w11, w10, w36])], [(0, [w38, w13, w6, w2, w3, w32, w5]), (0, [w38, w8, w13, w6, w3, w39, w5]), (0, [w38, w8, w13, w6, w2, w5, w33]), (0, [w51, w13, w6, w2, w3, w7, w34])], [(0, [w51, w13, w1, w43, w3, w12, w5]), (0, [w8, w13, w6, w45, w3, w7, w44]), (0, [w67, w8, w13, w2, w3, w4, w10]), (0, [w68, w8, w59, w2, w3, w4, w10]), (0, [w68, w8, w13, w78, w3, w4, w10]), (0, [w68, w8, w13, w2, w61, w4, w10])], [(0, [w8, w13, w1, w2, w3, w4, w34]), (0, [w68, w51, w8, w13, w6, w11, w31])], [(0, [w8, w13, w6, w25, w3, w4, w15]), (0, [w8, w13, w37, w25, w3, w4, w5])], [(1, [w38, w8, w13, w11, w4, w10])], [(0, [w8, w13, w6, w25, w3, w4, w5]), (0, [w8, w13, w21, w43, w3, w4, w46]), (0, [w51, w13, w1, w43, w3, w4, w10]), (0, [w51, w13, w1, w43, w3, w4, w44]), (0, [w8, w13, w6, w64, w65, w4, w5]), (0, [w68, w8, w13, w6, w65, w5, w27])], [(0, [w68, w13, w6, w3, w11, w7, w46])], [(0, [w38, w8, w2, w3, w4, w15, w24]), (0, [w51, w38, w8, w13, w11, w4, w10]), (0, [w13, w55, w1, w45, w3, w4, w5])]],
   [[(0, [w8, w13, w6, w35, w11, w4, w5]), (0, [w38, w8, w13, w6, w11, w5, w27]), (0, [w51, w8, w13, w55, w11, w4, w10]), (0, [w77, w13, w1, w43, w3, w4, w5]), (0, [w68, w8, w13, w56, w11, w4, w10]), (0, [w68, w51, w8, w37, w11, w4, w15])], [], [(0, [w13, w20, w1, w2, w3, w4, w5]), (0, [w8, w13, w6, w25, w3, w7, w5]), (0, [w55, w56, w1, w2, w3, w4, w5])], [(0, [w8, w13, w1, w43, w3, w4, w46])], [], [(0, [w68, w13, w2, w3, w7, w46, w10])], [(0, [w38, w8, w6, w2, w3, w12, w15]), (0, [w8, w13, w21, w45, w3, w4, w44])], [], [], [(0, [w68, w51, w13, w23, w3, w7, w5])], [(0, [w8, w13, w2, w25, w3, w4, w10]), (0, [w38, w13, w6, w1, w3, w12, w5]), (0, [w49, w8, w13, w6, w11, w4, w5]), (0, [w51, w8, w50, w6, w11, w4, w5]), (0, [w51, w8, w13, w6, w53, w4, w5]), (0, [w51, w8, w13, w6, w11, w4, w74]), (0, [w8, w13, w43, w45, w3, w4, w10])], [], [(0, [w8, w56, w6, w43, w3, w4, w15]), (0, [w51, w8, w21, w43, w3, w4, w15]), (0, [w51, w13, w29, w43, w3, w4, w5]), (0, [w51, w8, w30, w43, w3, w4, w5])], [(0, [w68, w51, w6, w3, w11, w7, w15])]],
   [[(0, [w68, w13, w6, w2, w3, w7, w34])], [(0, [w8, w13, w21, w25, w3, w4, w5]), (0, [w68, w51, w13, w1, w11, w12, w5])], [(0, [w8, w13, w6, w2, w3, w28, w34]), (1, [w38, w8, w6, w11, w4, w15])], [(0, [w51, w8, w13, w11, w4, w44, w10])], [(0, [w68, w51, w2, w3, w7, w15, w24])], [(0, [w51, w38, w8, w6, w11, w4, w15]), (0, [w49, w8, w13, w2, w3, w4, w10]), (0, [w51, w8, w50, w2, w3, w4, w10]), (0, [w51, w8, w13, w73, w3, w4, w10]), (0, [w51, w8, w13, w2, w54, w4, w10]), (0, [w68, w51, w13, w1, w11, w4, w10])], [(0, [w68, w51, w2, w3, w7, w15, w10])], [(0, [w8, w0, w6, w2, w3, w4, w5]), (0, [w8, w13, w6, w14, w3, w4, w5]), (0, [w8, w13, w6, w2, w17, w4, w5]), (0, [w8, w13, w6, w2, w3, w4, w18]), (0, [w68, w38, w8, w13, w11, w4, w10]), (0, [w68, w51, w8, w6, w11, w7, w15]), (0, [w68, w51, w8, w6, w3, w15, w36])], [(0, [w51, w13, w6, w2, w3, w7, w57]), (0, [w51, w13, w37, w2, w3, w7, w44])], [(0, [w8, w13, w2, w3, w35, w4, w10]), (0, [w38, w8, w13, w2, w3, w27, w10]), (0, [w8, w13, w2, w64, w62, w4, w10]), (0, [w51, w8, w13, w2, w64, w27, w10]), (0, [w8, w56, w2, w21, w3, w4, w44]), (0, [w68, w8, w13, w2, w62, w27, w10])], [(0, [w51, w13, w6, w45, w3, w7, w44])], [(0, [w68, w51, w8, w6, w11, w15, w36])], [(0, [w8, w13, w1, w45, w3, w4, w44])], [(0, [w67, w8, w6, w2, w3, w4, w15]), (0, [w68, w8, w6, w2, w3, w4, w69]), (0, [w68, w8, w6, w78, w3, w4, w15]), (0, [w68, w8, w6, w2, w61, w4, w15]), (0, [w68, w8, w13, w3, w12, w46, w10])]],
   [[(0, [w8, w13, w6, w2, w64, w27, w46]), (0, [w68, w51, w8, w3, w12, w15, w10]), (0, [w68, w8, w13, w6, w65, w5, w36])], [], [(0, [w8, w6, w2, w25, w3, w4, w15]), (0, [w13, w1, w43, w3, w62, w4, w5]), (0, [w51, w13, w1, w43, w3, w5, w27]), (0, [w8, w6, w43, w45, w3, w4, w15])], [(0, [w38, w13, w6, w2, w3, w7, w34])], [(0, [w8, w56, w21, w43, w3, w4, w5]), (0, [w68, w8, w13, w45, w11, w4, w10]), (0, [w51, w8, w13, w11, w63, w4, w10])], [(0, [w38, w13, w6, w3, w11, w7, w5]), (0, [w51, w13, w6, w64, w11, w7, w5]), (0, [w68, w13, w6, w62, w11, w7, w5])], [(0, [w13, w6, w1, w25, w3, w4, w5]), (0, [w38, w8, w13, w6, w11, w4, w15]), (0, [w38, w8, w13, w37, w11, w4, w5]), (0, [w51, w8, w55, w6, w11, w4, w15]), (0, [w51, w13, w1, w43, w3, w4, w46]), (0, [w68, w77, w8, w13, w3, w12, w10]), (0, [w68, w8, w56, w6, w11, w4, w15]), (0, [w68, w51, w8, w21, w11, w4, w15]), (0, [w68, w51, w13, w29, w11, w4, w5]), (0, [w68, w51, w8, w30, w11, w4, w5]), (0, [w68, w51, w8, w13, w11, w4, w40])], [(0, [w8, w13, w1, w25, w3, w4, w5])], [(0, [w8, w13, w6, w11, w4, w5, w34]), (0, [w8, w13, w6, w11, w4, w44, w46]), (0, [w68, w77, w13, w1, w11, w4, w5])], [(0, [w68, w13, w6, w43, w3, w7, w46]), (0, [w68, w6, w2, w3, w7, w15, w58])], [(0, [w8, w13, w6, w3, w11, w4, w34]), (0, [w8, w13, w6, w2, w3, w4, w48]), (0, [w8, w50, w6, w2, w3, w4, w46]), (0, [w8, w13, w6, w73, w3, w4, w46]), (0, [w8, w13, w6, w2, w54, w4, w46])], [(0, [w8, w13, w6, w43, w3, w28, w46]), (0, [w68, w6, w2, w3, w7, w46, w15])], [(0, [w68, w51, w8, w3, w12, w15, w24])], [(0, [w68, w13, w1, w45, w3, w28, w5])]]]
def T6 : Tab := (13, 14, c6_0)
def c7_0 : List (List (List Entry)) :=
  [[[(0, [w38, w8, w13, w6, w2, w3, w7, w5]), (0, [w38, w8, w13, w37, w2, w3, w4, w5]), (0, [w75, w51, w13, w1, w2, w3, w4, w5]), (0, [w51, w13, w55, w1, w2, w3, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w7, w5]), (0, [w51, w8, w13, w37, w43, w3, w4, w5]), (0, [w51, w13, w1, w2, w43, w3, w4, w5]), (0, [w51, w8, w13, w6, w2, w3, w7, w44]), (0, [w51, w8, w13, w37, w2, w3, w4, w44]), (0, [w68, w77, w13, w1, w2, w3, w4, w5]), (0, [w68, w13, w56, w1, w2, w3, w4, w5]), (0, [w68, w8, w13, w6, w45, w3, w7, w5]), (0, [w68, w8, w13, w37, w45, w3, w4, w5]), (0, [w68, w13, w1, w2, w45, w3, w4, w5]), (0, [w68, w8, w13, w6, w2, w3, w7, w46]), (0, [w68, w8, w13, w37, w2, w3, w4, w46]), (0, [w68, w51, w13, w1, w2, w3, w4, w15]), (0, [w68, w51, w13, w1, w2, w11, w4, w5]), (0, [w68, w51, w13, w1, w2, w3, w12, w5]), (0, [w68, w51, w8, w6, w2, w3, w7, w15]), (0, [w68, w51, w8, w13, w6, w11, w7, w5]), (0, [w68, w51, w8, w37, w2, w3, w4, w15]), (0, [w68, w51, w13, w29, w2, w3, w4, w5]), (0, [w68, w51, w8, w2, w30, w3, w4, w5]), (0, [w68, w51, w8, w13, w2, w3, w4, w40]), (0, [w68, w51, w8, w13, w37, w11, w4, w5]), (0, [w68, w51, w8, w13, w37, w3, w12, w5])], [], [], [], [], [(0, [w19, w8, w13, w6, w2, w3, w4, w5]), (0, [w8, w13, w20, w6, w2, w3, w4, w5]), (0, [w38, w8, w13, w6, w25, w3, w4, w5]), (0, [w8, w13, w6, w2, w25, w3, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w4, w34]), (0, [w8, w13, w6, w2, w3, w4, w5, w34]), (0, [w38, w8, w13, w2, w21, w3, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w4, w15]), (0, [w38, w8, w6, w2, w3, w4, w5, w15]), (0, [w38, w8, w13, w2, w3, w4, w5, w10]), (0, [w38, w8, w13, w6, w2, w11, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w12, w5]), (0, [w49, w8, w13, w6, w2, w3, w4, w5]), (0, [w51, w8, w50, w6, w2, w3, w4, w5]), (0, [w51, w8, w13, w6, w73, w3, w4, w5]), (0, [w51, w8, w13, w6, w2, w54, w4, w5]), (0, [w51, w8, w13, w6, w2, w3, w4, w74]), (0, [w75, w8, w13, w6, w45, w3, w4, w5]), (0, [w75, w8, w13, w6, w2, w3, w4, w46]), (0, [w75, w51, w8, w6, w2, w3, w4, w15]), (0, [w75, w51, w8, w13, w2, w3, w4, w10]), (0, [w75, w51, w8, w13, w6, w11, w4, w5]), (0, [w75, w51, w8, w13, w6, w3, w12, w5]), (0, [w8, w55, w56, w6, w2, w3, w4, w5]), (0, [w8, w13, w55, w6, w45, w3, w4, w5]), (0, [w8, w13, w55, w6, w2, w3, w4, w46]), (0, [w51, w8, w55, w2, w21, w3, w4, w5]), (0, [w51, w8, w55, w6, w2, w3, w4, w15]), (0, [w51, w8, w13, w6, w2, w3, w4, w57]), (0, [w51, w8, w13, w55, w2, w3, w4, w10]), (0, [w51, w8, w13, w55, w6, w11, w4, w5]), (0, [w51, w8, w13, w55, w6, w3, w12, w5]), (0, [w77, w8, w13, w6, w43, w3, w4, w5]), (0, [w8, w13, w56, w6, w43, w3, w4, w5]), (0, [w8, w13, w6, w43, w3, w4, w5, w46]), (0, [w51, w8, w13, w21, w43, w3, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w4, w15]), (0, [w8, w13, w6, w43, w45, w3, w4, w5]), (0, [w8, w13, w6, w2, w43, w3, w4, w46]), (0, [w51, w8, w6, w2, w43, w3, w4, w15]), (0, [w51, w8, w13, w2, w43, w3, w4, w10]), (0, [w51, w8, w13, w6, w43, w11, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w12, w5]), (0, [w77, w8, w13, w6, w2, w3, w4, w44]), (0, [w8, w13, w56, w6, w2, w3, w4, w44]), (0, [w8, w13, w6, w2, w45, w3, w4, w44]), (0, [w51, w8, w13, w2, w21, w3, w4, w44]), (0, [w8, w13, w6, w45, w3, w4, w5, w44]), (0, [w8, w13, w6, w2, w3, w4, w44, w46]), (0, [w51, w8, w6, w2, w3, w4, w44, w15]), (0, [w51, w8, w13, w2, w3, w4, w44, w10]), (0, [w51, w8, w13, w6, w11, w4, w5, w44]), (0, [w51, w8, w13, w6, w3, w12, w5, w44]), (0, [w67, w8, w13, w6, w2, w3, w4, w5]), (0, [w68, w8, w59, w6, w2, w3, w4, w5]), (0, [w68, w8, w13, w6, w78, w3, w4, w5]), (0, [w68, w8, w13, w6, w2, w61, w4, w5]), (0, [w68, w8, w13, w6, w2, w3, w4, w76]), (0, [w68, w77, w8, w6, w2, w3, w4, w15]), (0, [w68, w77, w8, w13, w2, w3, w4, w10]), (0, [w68, w77, w8, w13, w6, w11, w4, w5]), (0, [w68, w77, w8, w13, w6, w3, w12, w5]), (0, [w68, w8, w56, w2, w21, w3, w4, w5]), (0, [w68, w8, w56, w6, w2, w3, w4, w15]), (0, [w68, w8, w13, w6, w2, w3, w4, w58]), (0, [w68, w8, w13, w56, w2, w3, w4, w10]), (0, [w68, w8, w13, w56, w6, w11, w4, w5]), (0, [w68, w8, w13, w56, w6, w3, w12, w5]), (0, [w68, w8, w13, w21, w45, w3, w4, w5]), (0, [w68, w8, w13, w6, w45, w3, w4, w15]), (0, [w68, w8, w6, w2, w45, w3, w4, w15]), (0, [w68, w8, w13, w2, w45, w3, w4, w10]), (0, [w68, w8, w13, w6, w45, w11, w4, w5]), (0, [w68, w8, w13, w6, w45, w3, w12, w5]), (0, [w68, w8, w13, w2, w21, w3, w4, w46]), (0, [w68, w8, w6, w2, w3, w4, w46, w15]), (0, [w68, w8, w13, w2, w3, w4, w46, w10]), (0, [w68, w8, w13, w6, w11, w4, w5, w46]), (0, [w68, w8, w13, w6, w3, w12, w5, w46]), (0, [w68, w51, w13, w1, w2, w3, w7, w5]), (0, [w68, w51, w8, w2, w21, w3, w4, w15]), (0, [w68, w51, w8, w13, w21, w11, w4, w5]), (0, [w68, w51, w8, w13, w21, w3, w12, w5]), (0, [w68, w51, w8, w13, w2, w3, w4, w24]), (0, [w51, w8, w6, w2, w3, w4, w15, w57]), (0, [w68, w8, w6, w2, w3, w4, w15, w58]), (0, [w68, w51, w8, w2, w3, w4, w15, w24]), (0, [w68, w51, w8, w6, w2, w11, w4, w15]), (0, [w68, w51, w8, w6, w2, w3, w12, w15]), (0, [w68, w51, w8, w13, w6, w11, w4, w15]), (0, [w68, w51, w8, w13, w6, w3, w12, w15]), (0, [w68, w51, w8, w2, w3, w4, w15, w10]), (0, [w68, w51, w8, w6, w11, w4, w5, w15]), (0, [w68, w51, w8, w6, w3, w12, w5, w15]), (0, [w68, w51, w8, w13, w2, w11, w4, w10]), (0, [w68, w51, w8, w13, w2, w3, w12, w10]), (0, [w68, w51, w8, w13, w11, w4, w5, w10]), (0, [w68, w51, w8, w13, w3, w12, w5, w10]), (0, [w68, w51, w8, w13, w6, w11, w12, w5])], [], [], [], []],
   [[(1, [w38, w13, w1, w2, w3, w4, w5]), (1, [w51, w13, w1, w43, w3, w4, w5]), (1, [w68, w13, w1, w45, w3, w4, w5]), (1, [w68, w51, w13, w1, w11, w4, w5])], [], [(0, [w51, w13, w6, w2, w3, w64, w7, w5]), (0, [w68, w13, w6, w2, w3, w62, w7, w5]), (0, [w68, w51, w13, w6, w3, w11, w7, w5])], [], [], [(1, [w8, w13, w6, w25, w3, w4, w5]), (1, [w8, w13, w6, w2, w3, w4, w34]), (1, [w38, w8, w6, w2, w3, w4, w15]), (1, [w38, w8, w13, w2, w3, w4, w10]), (1, [w38, w8, w13, w6, w11, w4, w5]), (1, [w38, w8, w13, w6, w3, w12, w5]), (1, [w8, w13, w6, w43, w3, w4, w46]), (1, [w8, w13, w6, w45, w3, w4, w44]), (1, [w68, w51, w8, w6, w11, w4, w15]), (1, [w68, w51, w8, w6, w3, w12, w15]), (1, [w68, w51, w8, w13, w11, w4, w10]), (1, [w68, w51, w8, w13, w3, w12, w10])], [], [], [], []],
   [[(0, [w38, w13, w6, w1, w2, w3, w4, w5]), (0, [w38, w13, w6, w2, w3, w4, w7, w5]), (0, [w38, w8, w13, w6, w45, w3, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w4, w46]), (0, [w51, w8, w13, w6, w25, w3, w4, w5]), (0, [w51, w8, w13, w6, w2, w3, w4, w34]), (0, [w51, w38, w8, w6, w2, w3, w4, w15]), (0, [w51, w38, w8, w13, w2, w3, w4, w10]), (0, [w51, w38, w8, w13, w6, w11, w4, w5]), (0, [w51, w38, w8, w13, w6, w3, w12, w5]), (0, [w51, w8, w13, w6, w43, w3, w4, w46]), (0, [w51, w13, w6, w1, w43, w3, w4, w5]), (0, [w51, w8, w13, w6, w45, w3, w4, w44]), (0, [w51, w13, w6, w2, w3, w4, w7, w44]), (0, [w8, w13, w6, w45, w25, w3, w4, w5]), (0, [w68, w13, w6, w1, w45, w3, w4, w5]), (0, [w68, w8, w13, w6, w45, w3, w4, w46]), (0, [w8, w13, w6, w2, w3, w4, w46, w34]), (0, [w68, w13, w6, w2, w3, w4, w7, w46]), (0, [w68, w51, w13, w1, w2, w3, w4, w10]), (0, [w68, w51, w13, w6, w1, w11, w4, w5]), (0, [w68, w51, w13, w6, w1, w3, w12, w5]), (0, [w68, w51, w6, w2, w3, w4, w7, w15]), (0, [w68, w51, w13, w2, w3, w4, w7, w10]), (0, [w68, w51, w13, w6, w3, w7, w12, w5])], [], [], [], [], [(0, [w38, w8, w13, w6, w2, w3, w4, w10]), (0, [w51, w38, w13, w1, w2, w3, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w4, w10]), (0, [w68, w8, w13, w6, w45, w3, w4, w10]), (0, [w68, w51, w13, w1, w45, w3, w4, w5]), (0, [w68, w51, w13, w1, w2, w3, w4, w46]), (0, [w68, w51, w8, w13, w6, w11, w4, w10]), (0, [w68, w51, w8, w13, w6, w3, w12, w10])], [], [], [], []],
   [[], [], [], [], [], [], [], [(0, [w68, w38, w13, w6, w2, w3, w7, w5]), (0, [w68, w51, w13, w6, w43, w3, w7, w5]), (0, [w68, w51, w13, w6, w2, w3, w7, w44]), (0, [w68, w51, w8, w13, w6, w2, w3, w31])], [], []],
   [[], [], [], [], [], [], [], [], [], []],
   [[], [], [(0, [w38, w8, w13, w6, w2, w3, w28, w5]), (0, [w75, w51, w13, w6, w2, w3, w7, w5]), (0, [w51, w13, w55, w6, w2, w3, w7, w5]), (0, [w51, w8, w13, w6, w43, w3, w28, w5]), (0, [w51, w8, w13, w6, w2, w3, w28, w44]), (0, [w51, w13, w6, w2, w3, w7, w5, w44]), (0, [w68, w77, w13, w6, w2, w3, w7, w5]), (0, [w68, w13, w56, w6, w2, w3, w7, w5]), (0, [w68, w8, w13, w6, w45, w3, w28, w5]), (0, [w68, w8, w13, w6, w2, w3, w28, w46]), (0, [w68, w13, w6, w2, w3, w7, w5, w46]), (0, [w68, w51, w13, w2, w21, w3, w7, w5]), (0, [w68, w51, w13, w6, w2, w3, w7, w15]), (0, [w68, w51, w6, w2, w3, w7, w5, w15]), (0, [w68, w51, w13, w2, w3, w7, w5, w10]), (0, [w68, w51, w8, w6, w2, w3, w28, w15]), (0, [w68, w51, w8, w13, w2, w3, w28, w10]), (0, [w68, w51, w8, w13, w6, w11, w28, w5]), (0, [w68, w51, w13, w6, w2, w3, w32, w5]), (0, [w68, w51, w8, w13, w6, w3, w39, w5]), (0, [w68, w51, w8, w13, w6, w2, w5, w33])], [], [], [], [], [(0, [w38, w8, w13, w1, w2, w3, w4, w5]), (0, [w51, w8, w13, w1, w43, w3, w4, w5]), (0, [w51, w8, w13, w1, w2, w3, w4, w44]), (0, [w68, w8, w13, w1, w45, w3, w4, w5]), (0, [w68, w8, w13, w1, w2, w3, w4, w46]), (0, [w68, w51, w13, w1, w2, w3, w28, w5]), (0, [w68, w51, w8, w1, w2, w3, w4, w15]), (0, [w68, w51, w8, w13, w1, w11, w4, w5]), (0, [w68, w51, w13, w37, w2, w3, w7, w5])], [], []],
   [[], [], [(1, [w38, w13, w6, w2, w3, w7, w5]), (1, [w51, w13, w6, w2, w3, w7, w44]), (1, [w68, w13, w6, w2, w3, w7, w46]), (1, [w68, w51, w6, w2, w3, w7, w15])], [], [(0, [w8, w13, w6, w2, w3, w35, w4, w5]), (0, [w38, w8, w13, w6, w3, w11, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w5, w27]), (0, [w8, w13, w6, w43, w3, w62, w4, w5]), (0, [w51, w8, w13, w6, w3, w63, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w5, w27]), (0, [w8, w13, w6, w45, w3, w64, w4, w5]), (0, [w8, w13, w6, w2, w64, w62, w4, w5]), (0, [w8, w13, w6, w2, w3, w64, w4, w46]), (0, [w51, w8, w6, w2, w3, w64, w4, w15]), (0, [w51, w8, w13, w2, w3, w64, w4, w10]), (0, [w51, w8, w13, w6, w64, w11, w4, w5]), (0, [w51, w8, w13, w6, w3, w64, w12, w5]), (0, [w51, w8, w13, w6, w2, w64, w5, w27]), (0, [w8, w13, w6, w2, w3, w62, w4, w44]), (0, [w51, w8, w13, w6, w3, w11, w4, w44]), (0, [w51, w8, w13, w6, w2, w3, w27, w44]), (0, [w68, w8, w13, w6, w3, w65, w4, w5]), (0, [w68, w8, w13, w6, w45, w3, w5, w27]), (0, [w68, w8, w6, w2, w3, w62, w4, w15]), (0, [w68, w8, w13, w2, w3, w62, w4, w10]), (0, [w68, w8, w13, w6, w62, w11, w4, w5]), (0, [w68, w8, w13, w6, w3, w62, w12, w5]), (0, [w68, w8, w13, w6, w2, w62, w5, w27]), (0, [w68, w8, w13, w6, w3, w11, w4, w46]), (0, [w68, w8, w13, w6, w2, w3, w27, w46]), (0, [w68, w51, w8, w6, w3, w11, w4, w15]), (0, [w68, w51, w8, w6, w2, w3, w27, w15]), (0, [w68, w51, w8, w13, w3, w11, w4, w10]), (0, [w68, w51, w8, w13, w2, w3, w27, w10]), (0, [w51, w8, w13, w6, w11, w63, w4, w5]), (0, [w68, w8, w13, w6, w11, w65, w4, w5]), (0, [w68, w51, w8, w13, w6, w11, w5, w36]), (0, [w68, w51, w8, w13, w6, w11, w5, w27]), (0, [w68, w51, w8, w13, w6, w3, w5, w36])], [], [], [], [], [(0, [w51, w13, w1, w2, w3, w64, w4, w5]), (0, [w68, w13, w1, w2, w3, w62, w4, w5]), (0, [w68, w51, w13, w1, w3, w11, w4, w5]), (0, [w68, w51, w13, w1, w2, w3, w5, w27])]],
   [[], [], [(0, [w38, w8, w13, w6, w3, w4, w12, w5]), (0, [w51, w8, w13, w6, w3, w4, w12, w44]), (0, [w68, w8, w13, w6, w3, w4, w12, w46]), (0, [w68, w51, w8, w6, w3, w4, w12, w15]), (0, [w68, w51, w8, w13, w3, w4, w12, w10])], [], [], [], [], [(0, [w51, w38, w13, w6, w2, w3, w7, w5]), (0, [w68, w51, w13, w6, w45, w3, w7, w5]), (0, [w68, w51, w13, w6, w2, w3, w7, w46])], [], []],
   [[], [], [], [], [(0, [w68, w38, w13, w1, w2, w3, w4, w5]), (0, [w68, w51, w13, w1, w43, w3, w4, w5]), (0, [w68, w51, w13, w1, w2, w3, w4, w44]), (0, [w68, w51, w8, w13, w23, w3, w4, w5])], [], [], [], [], [(0, [w38, w8, w13, w6, w43, w3, w4, w5]), (0, [w38, w8, w13, w6, w2, w3, w4, w44]), (0, [w68, w8, w13, w6, w25, w3, w4, w5]), (0, [w68, w8, w13, w6, w2, w3, w4, w34]), (0, [w68, w38, w8, w6, w2, w3, w4, w15]), (0, [w68, w38, w8, w13, w2, w3, w4, w10]), (0, [w68, w38, w8, w13, w6, w11, w4, w5]), (0, [w68, w38, w8, w13, w6, w3, w12, w5]), (0, [w8, w13, w6, w43, w25, w3, w4, w5]), (0, [w51, w8, w13, w6, w43, w3, w4, w44]), (0, [w68, w8, w13, w6, w43, w3, w4, w46]), (0, [w8, w13, w6, w2, w3, w4, w44, w34]), (0, [w68, w8, w13, w6, w45, w3, w4, w44])]],
   [[], [], [], [], [], [], [], [], [], []]]
def T7 : Tab := (10, 10, c7_0)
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
theorem lev5 : TabOK 5 T5 := level_ok up5 (by
  simp only [T5, List.all_append, c5_0_ok, Bool.and_self])
theorem up6 : ∀ k, TabOK k (lvUpTo 6 k) := up_step up5 (by simpa [lvAll] using lev5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_0_ok : c6_0.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 6) 6 s.1 s.2)))) = true := by
  decide +kernel
theorem lev6 : TabOK 6 T6 := level_ok up6 (by
  simp only [T6, List.all_append, c6_0_ok, Bool.and_self])
theorem up7 : ∀ k, TabOK k (lvUpTo 7 k) := up_step up6 (by simpa [lvAll] using lev6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_0_ok : c7_0.all (fun row => row.all (fun bk => bk.all
    (fun s => !(optO (lvUpTo 7) 7 s.1 s.2)))) = true := by
  decide +kernel
theorem lev7 : TabOK 7 T7 := level_ok up7 (by
  simp only [T7, List.all_append, c7_0_ok, Bool.and_self])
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

end Size13109
end PEqualNP.Outside.L_meta_123333

theorem PEqualNP.Outside.L_meta_123333 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 6) => (13109 : ℕ).testBit (6 * u.val + v.val)) 9) := by
  rintro ⟨C, hc, hs, hr⟩
  exact PEqualNP.Outside.L_meta_123333.Size13109.no_small C hc hs hr
