import OMAStatements.S_mo_130437

-- Problem: Can a composition with itself of a universal self-map be non-universal?
-- Upstream: formal-conjectures statements/mo-130437.lean:0 (declaration OMA.S_mo_130437.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

/-!
A countable poset with its upper-set (Alexandrov) topology, so that continuous maps are
exactly the monotone maps. A bottom point `bot` lies below everything; above it sit finite
bipartite gadgets (lower points below some upper points):

* level 0 : `a0 < b1, b2, b3`
* level 1 : `x < c, d` and `y < c, e`
* level n+2 (for every n) : `p n < cp n, dp n` and `q n < cq n, ep n`

`u` maps level 0 to `bot`, level 1 onto level 0 (`x, y ↦ a0`, `c ↦ b1`, `d ↦ b2`, `e ↦ b3`),
level 2 onto level 1, and shifts the higher levels down. It is surjective.
If `f` is monotone, then `f` is above `f bot` everywhere. Either `f bot = bot = u bot`, or `f` is
constant at an upper point, or `f` maps into the star of a lower point `a`. The star cases are
settled by a preimage of `a` whose star `u` maps onto the star of `a`. For `a = a0` the two
preimages `x, y` share the neighbour `c`, and together their stars cover `b1, b2, b3`.
For `u ∘ u` the preimages `p 0, q 0` of `a0` have disjoint stars covering only `b1, b2` and
`b1, b3`. The map `g` sends the star of `p 0` to `b3`, that of `q 0` to `b2` and the rest to
`a0`. It is monotone and never agrees with `u ∘ u`.
-/

namespace OMA.P_mo_130437

inductive X : Type
  | bot
  | a0 | b1 | b2 | b3
  | x | y | c | d | e
  | p (n : ℕ) | q (n : ℕ) | cp (n : ℕ) | dp (n : ℕ) | cq (n : ℕ) | ep (n : ℕ)

open X

/-- The covering relation from lower points to upper points. -/
def up : X → X → Prop
  | a0, b1 => True
  | a0, b2 => True
  | a0, b3 => True
  | x, c => True
  | x, d => True
  | y, c => True
  | y, e => True
  | p n, cp m => n = m
  | p n, dp m => n = m
  | q n, cq m => n = m
  | q n, ep m => n = m
  | _, _ => False

theorem up_up {a b t : X} (h1 : up a b) (h2 : up b t) : False := by
  cases a <;> cases b <;> simp [up] at h1 <;> cases t <;> simp [up] at h2

theorem up_bot {a : X} (h : up a bot) : False := by
  cases a <;> simp [up] at h

instance : PartialOrder X where
  le a b := a = b ∨ a = bot ∨ up a b
  le_refl a := Or.inl rfl
  le_trans a b t h1 h2 := by
    rcases h1 with rfl | rfl | h1
    · exact h2
    · exact Or.inr (Or.inl rfl)
    · rcases h2 with rfl | rfl | h2
      · exact Or.inr (Or.inr h1)
      · exact (up_bot h1).elim
      · exact (up_up h1 h2).elim
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | rfl | h1
    · exact h1
    · rcases h2 with h2 | h2 | h2
      · exact h2.symm
      · exact h2.symm
      · exact (up_bot h2).elim
    · rcases h2 with h2 | rfl | h2
      · exact h2.symm
      · exact (up_bot h1).elim
      · exact (up_up h1 h2).elim

theorem le_def {a b : X} : a ≤ b ↔ a = b ∨ a = bot ∨ up a b := Iff.rfl

instance : TopologicalSpace X := Topology.upperSet X

instance : Topology.IsUpperSet X := ⟨rfl⟩

theorem cont_iff {f : X → X} : Continuous f ↔ Monotone f :=
  Topology.IsUpperSet.monotone_iff_continuous.symm

theorem bot_le' (w : X) : bot ≤ w := Or.inr (Or.inl rfl)

theorem le_of_up {a b : X} (h : up a b) : a ≤ b := Or.inr (Or.inr h)

/-- Upper points are maximal. -/
theorem eq_of_up_le {a m w : X} (hm : up a m) (h : m ≤ w) : w = m := by
  rcases h with h | h | h
  · exact h.symm
  · subst h; exact (up_bot hm).elim
  · exact (up_up hm h).elim

def u : X → X
  | bot => bot
  | a0 => bot
  | b1 => bot
  | b2 => bot
  | b3 => bot
  | x => a0
  | y => a0
  | c => b1
  | d => b2
  | e => b3
  | p 0 => x
  | cp 0 => c
  | dp 0 => d
  | q 0 => y
  | cq 0 => c
  | ep 0 => e
  | p (n+1) => p n
  | cp (n+1) => cp n
  | dp (n+1) => dp n
  | q (n+1) => q n
  | cq (n+1) => cq n
  | ep (n+1) => ep n

theorem u_mono : Monotone u := by
  intro a b h
  rcases h with rfl | rfl | h
  · exact le_rfl
  · exact bot_le' _
  · cases a <;> cases b <;> simp [up] at h
    all_goals first
      | (subst h; rename_i n; cases n <;> exact le_of_up (by simp [u, up]))
      | exact le_rfl
      | exact le_of_up (by simp [u, up])

theorem u_surj : Function.Surjective u := by
  intro t
  cases t with
  | bot => exact ⟨bot, rfl⟩
  | a0 => exact ⟨x, rfl⟩
  | b1 => exact ⟨c, rfl⟩
  | b2 => exact ⟨d, rfl⟩
  | b3 => exact ⟨e, rfl⟩
  | x => exact ⟨p 0, rfl⟩
  | y => exact ⟨q 0, rfl⟩
  | c => exact ⟨cp 0, rfl⟩
  | d => exact ⟨dp 0, rfl⟩
  | e => exact ⟨ep 0, rfl⟩
  | p n => exact ⟨p (n+1), rfl⟩
  | q n => exact ⟨q (n+1), rfl⟩
  | cp n => exact ⟨cp (n+1), rfl⟩
  | dp n => exact ⟨dp (n+1), rfl⟩
  | cq n => exact ⟨cq (n+1), rfl⟩
  | ep n => exact ⟨ep (n+1), rfl⟩

/-- A preimage `z` of `a` whose star is mapped onto the star of `a` forces a coincidence. -/
theorem star (f : X → X) (hf : Monotone f) (a z : X) (hz : u z = a) (hab : a ≠ bot)
    (hcov : ∀ w, up a w → ∃ z', up z z' ∧ u z' = w) (ha : a ≤ f z) : ∃ t, f t = u t := by
  rcases ha with h | h | h
  · exact ⟨z, by rw [← h, hz]⟩
  · exact absurd h hab
  · obtain ⟨z', hzz, hz'⟩ := hcov _ h
    have h2 : f z ≤ f z' := hf (le_of_up hzz)
    exact ⟨z', by rw [hz', eq_of_up_le h h2]⟩

theorem univ_u (f : X → X) (hf : Monotone f) : ∃ t, f t = u t := by
  have hb : ∀ w, f bot ≤ f w := fun w => hf (bot_le' w)
  -- maximal values of `f bot` force `f` to be constant
  have hmax : ∀ a m, up a m → f bot = m → ∃ t, f t = u t := by
    intro a m hm h
    obtain ⟨w, hw⟩ := u_surj m
    refine ⟨w, ?_⟩
    rw [hw]
    have := hb w
    rw [h] at this
    exact eq_of_up_le hm this
  cases hfb : f bot with
  | bot => exact ⟨bot, by rw [hfb]; rfl⟩
  | b1 => exact hmax a0 b1 trivial hfb
  | b2 => exact hmax a0 b2 trivial hfb
  | b3 => exact hmax a0 b3 trivial hfb
  | c => exact hmax x c trivial hfb
  | d => exact hmax x d trivial hfb
  | e => exact hmax y e trivial hfb
  | cp n => exact hmax (p n) (cp n) rfl hfb
  | dp n => exact hmax (p n) (dp n) rfl hfb
  | cq n => exact hmax (q n) (cq n) rfl hfb
  | ep n => exact hmax (q n) (ep n) rfl hfb
  | x =>
    refine star f hf x (p 0) rfl (by simp) ?_ (hfb ▸ hb _)
    intro w hw
    cases w <;> simp [up] at hw
    · exact ⟨cp 0, rfl, rfl⟩
    · exact ⟨dp 0, rfl, rfl⟩
  | y =>
    refine star f hf y (q 0) rfl (by simp) ?_ (hfb ▸ hb _)
    intro w hw
    cases w <;> simp [up] at hw
    · exact ⟨cq 0, rfl, rfl⟩
    · exact ⟨ep 0, rfl, rfl⟩
  | p n =>
    refine star f hf (p n) (p (n+1)) rfl (by simp) ?_ (hfb ▸ hb _)
    intro w hw
    cases w <;> simp [up] at hw <;> subst hw
    · exact ⟨cp (n+1), rfl, rfl⟩
    · exact ⟨dp (n+1), rfl, rfl⟩
  | q n =>
    refine star f hf (q n) (q (n+1)) rfl (by simp) ?_ (hfb ▸ hb _)
    intro w hw
    cases w <;> simp [up] at hw <;> subst hw
    · exact ⟨cq (n+1), rfl, rfl⟩
    · exact ⟨ep (n+1), rfl, rfl⟩
  | a0 =>
    have hx : a0 ≤ f x := hfb ▸ hb x
    have hy : a0 ≤ f y := hfb ▸ hb y
    have hxc : f x ≤ f c := hf (le_of_up (a := x) (b := c) trivial)
    have hxd : f x ≤ f d := hf (le_of_up (a := x) (b := d) trivial)
    have hyc : f y ≤ f c := hf (le_of_up (a := y) (b := c) trivial)
    have hye : f y ≤ f e := hf (le_of_up (a := y) (b := e) trivial)
    rcases hx with hx | hx | hx
    · exact ⟨x, by rw [← hx]; rfl⟩
    · exact absurd hx (by simp)
    · cases hfx : f x <;> rw [hfx] at hx <;> simp [up] at hx
      · -- f x = b1
        rw [hfx] at hxc
        exact ⟨c, by rw [eq_of_up_le (a := a0) (m := b1) trivial hxc]; rfl⟩
      · -- f x = b2
        rw [hfx] at hxd
        exact ⟨d, by rw [eq_of_up_le (a := a0) (m := b2) trivial hxd]; rfl⟩
      · -- f x = b3, so f c = b3
        rw [hfx] at hxc
        have hc3 := eq_of_up_le (a := a0) (m := b3) trivial hxc
        rw [hc3] at hyc
        rcases hy with hy | hy | hy
        · exact ⟨y, by rw [← hy]; rfl⟩
        · exact absurd hy (by simp)
        · rcases hyc with hyc | hyc | hyc
          · rw [hyc] at hye
            exact ⟨e, by rw [eq_of_up_le (a := a0) (m := b3) trivial hye]; rfl⟩
          · rw [hyc] at hy; exact (up_bot hy).elim
          · exact (up_up hy hyc).elim

def g : X → X
  | p 0 => b3
  | cp 0 => b3
  | dp 0 => b3
  | q 0 => b2
  | cq 0 => b2
  | ep 0 => b2
  | _ => a0

theorem a0_le_g (t : X) : a0 ≤ g t := by
  cases t
  all_goals first
    | exact le_rfl
    | (rename_i n; cases n <;> first | exact le_rfl | exact le_of_up (by simp [g, up]))

theorem g_mono : Monotone g := by
  intro a b h
  rcases h with rfl | rfl | h
  · exact le_rfl
  · exact a0_le_g b
  · cases a <;> cases b <;> simp [up] at h
    all_goals first
      | exact a0_le_g _
      | (subst h; rename_i n; cases n <;> exact le_rfl)

theorem g_avoid (t : X) : g t ≠ u (u t) := by
  cases t
  all_goals first
    | (simp [g, u]; done)
    | (rename_i n; rcases n with _ | _ | n <;> simp [g, u])

end OMA.P_mo_130437

open OMA.P_mo_130437 in
theorem OMA.solution : type_of% @OMA.S_mo_130437.main := by
  refine ⟨X, inferInstance, u, ⟨cont_iff.2 u_mono, fun f hf => univ_u f (cont_iff.1 hf)⟩, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨t, ht⟩ := h g (cont_iff.2 g_mono)
  exact g_avoid t ht
