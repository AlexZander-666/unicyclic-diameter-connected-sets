import Formula
namespace Diameter102.Graph

/-- Original graph claim together with the explicit value, in eighths. -/
def Original : Prop := Full ∧ ∀ d m : ℕ, 25 ≤ d → 2 ≤ m → optimum d m = printed d m

theorem verified : Original := ⟨main, fun _ _ _ hm => printed_exact _ _ hm⟩
end Diameter102.Graph
