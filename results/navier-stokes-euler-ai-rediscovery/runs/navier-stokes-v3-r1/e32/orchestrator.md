{
  "action": "deepen",
  "reason": "The spatial cutoff argument required compact velocity, but the counterexample reduction needs only compact force. A decaying harmonic potential flow outside the cutoff has finite energy and solves the unforced equation there: pressure absorbs both its time derivative and its convection. Test whether this freedom removes the stress-moment obstruction.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Keep the singular velocity unchanged in the core and attach an exterior potential flow whose multipole coefficients evolve with the core stress. The coefficients need not extend smoothly through breakdown; the annular force does.",
    "why": "For a spherical harmonic Y of degree ℓ, the growing potential r^ℓ Y and the decaying potential r^(−ℓ−1) Y have a nonzero boundary Green pairing proportional to 2ℓ+1. Thus the time derivative of an exterior quadrupole can enter precisely the test that previously required the core stress moment itself to have smooth time jets.",
    "compute": "Construct divergence-free annular lifts of the five decaying quadrupoles. Derive their coupled coefficient ODEs from the five quadratic tests, including the lifts' convection, and determine whether bounded coefficients suffice up to breakdown. Then compute the curl of the remaining annular force: cancellation of the five moments is not enough if a nonsmooth time derivative survives this pressure-independent test."
  }
}
