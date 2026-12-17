import Search30
namespace Oscov
theorem checkSmall : (List.range 31).all lastCheck = true := by native_decide
#print axioms checkSmall
end Oscov
