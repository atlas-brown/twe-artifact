module

public import Accordion.WE.Norm.ToWalk.Properties

@[expose] public section

namespace Accordion

namespace WE

namespace Norm

open scoped Accordion.Formula
open ToWalk

variable {Γ X : Type}

namespace Formula

/-- The reduction of WE + NORM to WE + WALK (Fig. 7). -/
def toWalk (φ : Formula Γ X) : Walk.Formula Γ (ToWalk.Vars Γ X) :=
  guards φ ⋏ φ.bind Atom.toWalk

@[grind =]
theorem toWalk_equisat [Ord Γ] [Std.TransOrd Γ] [Std.LawfulEqOrd Γ] (φ : Formula Γ X) :
    Walk.Formula.SAT (toWalk φ) ↔ SAT φ :=
  guards_bind_toWalk_equisat φ

end Formula

end Norm

end WE

end Accordion

end
