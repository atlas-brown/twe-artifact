module

public import Accordion.WE.LenEq.ToWalk.Properties
public import Accordion.WE.Norm.ToWalk.Defs

@[expose] public section

namespace Accordion

namespace WE

namespace Norm

open scoped Accordion.Formula Walk
open ToWalk LenEq.ToWalk Accordion.Path

variable {Γ X : Type} [Ord Γ]

namespace ToWalk

theorem evalPath_toWalk {m : Walk.Model Γ (Vars Γ X)} {p : Path Γ X}
    (h : ∀ q ∈ p.normArgs, m ⊨ walk q) :
    m.evalPath p.toWalk = (sourceModel m).evalPath p := by
  induction p with
  | concat p q ihp ihq =>
      obtain ⟨hp, hq⟩ := List.forall_mem_append.1 h
      show m.evalPath (.concat _ _) = _
      simp only [Walk.Model.evalPath, Model.evalPath, ihp hp, ihq hq]
  | norm p ih =>
      show m.σLoc (.norm p) = ((sourceModel m).evalPath p).norm
      rw [LenEq.ToWalk.eq_norm_of_sat_treeWalk (h p List.mem_cons_self),
        ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
  | _ => rfl

theorem sat_toWalk_atom {m : Walk.Model Γ (Vars Γ X)} {φ : Formula Γ X} (hg : m ⊨ guards φ)
    {A : Atom Γ X} (hA : A ∈ φ.atoms) :
    m ⊨ A.toWalk ↔ Sat.sat (sourceModel m) A := by
  have h : ∀ q ∈ A.normArgs, m ⊨ walk q := fun q hq =>
    (Accordion.Formula.sat_bigConj _ _).1 hg _
      (List.mem_map_of_mem (List.mem_flatMap.2 ⟨A, hA, hq⟩))
  cases A with
  | pathEq p q =>
      obtain ⟨hp, hq⟩ := List.forall_mem_append.1 h
      change m.evalPath p.toWalk = m.evalPath q.toWalk ↔
        (sourceModel m).evalPath p = (sourceModel m).evalPath q
      rw [evalPath_toWalk hp, evalPath_toWalk hq]

theorem traverse_descend_append_of_hasDir {w v : GroundWord Γ}
    {δ : FileTree.Entries Γ (FileTree Γ)} (h : HasDir (w ++ v) δ) (frames : FileTree.Frames Γ) :
    ∃ frames' δ', FileTree.Zipper.traverse (descend w) ⟨frames, .tree (.dirc δ)⟩ =
      some ⟨frames', .tree (.dirc δ')⟩ ∧ HasDir v δ' := by
  induction w generalizing δ frames with
  | nil => exact ⟨frames, δ, rfl, h⟩
  | cons a w ih =>
      obtain ⟨δa, ha, hwa⟩ := h
      obtain ⟨frames', δ', hz, hv⟩ := ih hwa (frames.push (δ.erase a) a)
      refine ⟨frames', δ', ?_, hv⟩
      rw [descend, FileTree.Zipper.traverse_join]
      simpa [Path.init, FileTree.Zipper.traverse, FileTree.Zipper.move, FileTree.Zipper.down,
        show δ.lookup a = _ from ha] using hz

theorem resolve_of_hasDir_trajectory [Std.TransOrd Γ] [Std.LawfulEqOrd Γ]
    {δ : FileTree.Entries Γ (FileTree Γ)} (hδ : (FileTree.dirc δ).Canonical) :
    ∀ {p : Accordion.Path Γ}, (∀ w ∈ trajectory p, HasDir w δ) →
      ∃ C δ', FileTree.resolve p (.dirc δ) = some (C, .tree (.dirc δ'))
  | .nil, _ => ⟨_, δ, rfl⟩
  | .app p c, h => by
      obtain ⟨C, δp, hr⟩ := resolve_of_hasDir_trajectory hδ fun w hw =>
        h w (List.mem_append_left _ hw)
      obtain ⟨⟨frames, focus⟩, hz, hCf⟩ := Option.map_eq_some_iff.1 hr
      simp only [Prod.mk.injEq] at hCf
      obtain ⟨rfl, rfl⟩ := hCf
      obtain ⟨frames', δ', hm⟩ : ∃ frames' δ',
          FileTree.Zipper.move c ⟨frames, .tree (.dirc δp)⟩ =
            some ⟨frames', .tree (.dirc δ')⟩ := by
        cases c with
        | name a =>
            have hw := h _ (List.mem_append_right _ (List.mem_singleton_self _))
            change HasDir (p.norm.names ++ [a]) δ at hw
            obtain ⟨fr, δw, ht, δa, ha, -⟩ := traverse_descend_append_of_hasDir hw .nil
            have hr' : FileTree.resolve (descend p.norm.names) (.dirc δ) =
                some (fr.ctx, .tree (.dirc δw)) := by
              simp [FileTree.resolve, FileTree.Zipper.zip, ht]
            have e := FileTree.resolve_eq_of_norm_eq hδ hr hr'
              (by rw [norm_descend, descend_names_of_linear (linear_norm p)])
            simp only [Prod.mk.injEq, FileTree.Focus.tree.injEq, FileTree.dirc.injEq] at e
            obtain ⟨-, rfl⟩ := e
            exact ⟨frames.push (δp.erase a) a, δa, by
              simp [FileTree.Zipper.move, FileTree.Zipper.down,
                show FileTree.Entries.lookup _ a = _ from ha]⟩
        | parent => cases frames <;> exact ⟨_, _, rfl⟩
        | self => exact ⟨_, _, rfl⟩
        | empty => exact ⟨_, _, rfl⟩
      exact ⟨frames'.ctx, δ', by simp [FileTree.resolve, FileTree.Zipper.traverse, hz, hm]⟩

theorem evalPath_toWalk_toWalk (φ : Formula Γ X) (m : Model Γ X) (p : Path Γ X) :
    (Model.toWalk φ m).evalPath p.toWalk = m.evalPath p := by
  induction p with
  | concat p q ihp ihq =>
      show (Model.toWalk φ m).evalPath (.concat _ _) = _
      simp only [Walk.Model.evalPath, Model.evalPath, ihp, ihq]
  | _ => rfl

theorem sat_toWalk_guards [Std.TransOrd Γ] [Std.LawfulEqOrd Γ] (φ : Formula Γ X)
    (m : Model Γ X) : Model.toWalk φ m ⊨ guards φ := by
  rw [guards, Accordion.Formula.sat_bigConj]
  intro ψ hψ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hψ
  obtain ⟨C, δ', hr⟩ := resolve_of_hasDir_trajectory (mkdirs_canonical (dirWords φ m))
    fun w hw => hasDir_mkdirs (List.mem_flatMap.2 ⟨p, hp, hw⟩)
  exact sat_treeWalk_of_resolve rfl (evalPath_toWalk_toWalk φ m p) hr rfl

theorem wf_toWalk [Std.TransOrd Γ] (φ : Formula Γ X) (m : Model Γ X) :
    (Model.toWalk φ m).WF :=
  ⟨fun l => by cases l; exact linear_norm _, fun _ => mkdirs_canonical _⟩

end ToWalk

theorem Formula.guards_bind_toWalk_equisat [Std.TransOrd Γ] [Std.LawfulEqOrd Γ]
    (φ : Formula Γ X) :
    Walk.Formula.SAT (guards φ ⋏ φ.bind Atom.toWalk) ↔ Formula.SAT φ := by
  constructor
  · rintro ⟨m, -, hg, hφ⟩
    exact ⟨sourceModel m,
      (Accordion.Formula.sat_bind _ m _ φ fun _ hA => sat_toWalk_atom hg hA).1 hφ⟩
  · rintro ⟨m, hφ⟩
    exact ⟨_, wf_toWalk φ m, sat_toWalk_guards φ m,
      (Accordion.Formula.sat_bind _ _ _ φ fun _ hA =>
        sat_toWalk_atom (sat_toWalk_guards φ m) hA).2 hφ⟩

end Norm

end WE

end Accordion

end
