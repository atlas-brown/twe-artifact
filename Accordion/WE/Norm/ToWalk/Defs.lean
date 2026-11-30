module

public import Accordion.WE.LenEq.ToWalk.Defs

@[expose] public section

namespace Accordion

namespace WE

namespace Norm

open scoped Accordion.Formula Walk

variable {Γ X : Type}

namespace ToWalk

inductive Loc (Γ X : Type) where
  | norm (p : Norm.Path Γ X)

abbrev Vars (Γ X : Type) : Walk.Vars where
  Path := X
  Loc := Loc Γ X
  Tree := Unit

def trajectory : Accordion.Path Γ → List (GroundWord Γ)
  | .nil => [[]]
  | .app p c => trajectory p ++ [(Accordion.Path.app p c).norm.names]

def sourceModel (m : Walk.Model Γ (Vars Γ X)) : Model Γ X where
  σPath := m.σPath

end ToWalk

namespace Path

def toWalk : Path Γ X → Walk.Path Γ (ToWalk.Vars Γ X)
  | .nil => ε
  | .letter a => .letter a
  | .empty => .empty
  | .self => .self
  | .parent => .parent
  | .var x => .var x
  | .concat p q => toWalk p ++ toWalk q
  | .norm p => .loc (.norm p)

def normArgs : Path Γ X → List (Path Γ X)
  | .concat p q => normArgs p ++ normArgs q
  | .norm p => p :: normArgs p
  | _ => []

end Path

namespace Atom

def normArgs : Atom Γ X → List (Path Γ X)
  | .pathEq p q => p.normArgs ++ q.normArgs

def toWalk : Atom Γ X → Walk.Formula Γ (ToWalk.Vars Γ X)
  | .pathEq p q => p.toWalk ≐ q.toWalk

end Atom

namespace ToWalk

def walk (p : Path Γ X) : Walk.Formula Γ (Vars Γ X) :=
  () ⊢ p.toWalk ⇝ Loc.norm p

def guards (φ : Formula Γ X) : Walk.Formula Γ (Vars Γ X) :=
  Accordion.Formula.bigConj ((φ.atoms.flatMap Atom.normArgs).map walk)

def dirWords (φ : Formula Γ X) (m : Model Γ X) : List (GroundWord Γ) :=
  (φ.atoms.flatMap Atom.normArgs).flatMap fun p => trajectory (m.evalPath p)

end ToWalk

open ToWalk

def Model.toWalk [Ord Γ] (φ : Formula Γ X) (m : Model Γ X) :
    Walk.Model Γ (ToWalk.Vars Γ X) where
  σPath := m.σPath
  σLoc | .norm p => (m.evalPath p).norm
  θ _ := .tree (.dirc (LenEq.ToWalk.mkdirs (dirWords φ m)))

end Norm

end WE

end Accordion

end
