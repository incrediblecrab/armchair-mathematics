{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the calibrated affine core completes one axial stretch doubling. Matching another pressure derivative at time zero would still leave this unanswered. One doubling would not prove `answer_notP`, but it gives a concrete test before trying to iterate the construction.",
  "hypothesis": {
    "idea": "For the calibrated datum, let J(t) be the axial derivative of the particle flow at the fixed origin. Symmetry gives J'' = -p_zz(0,t) J, with J(0) = J'(0) = 1. Compare it with the affine stretch 1/(1-t) at T = 3/5, where the reference stretch is 5/2 and there is a margin of 1/2 for doubling.",
    "why": "The comparison requires only a signed integral of the pressure defect, not pointwise agreement with affine pressure. Its kernel is positive, so cancellations over the leg can be retained.",
    "compute": "Set K(T,s) = ((1-s)^2/(1-T) - (1-T)^2/(1-s))/3. The exact stretch loss is 1/(1-T) - J(T) = ∫₀ᵀ K(T,s) J(s) [p_zz(0,s) + 2/(1-s)^2] ds. Use validated Lagrangian time steps for the full smoothed datum to certify existence through T and an upper bound of 1/2 on this integral. Include the pressure contribution between and outside the shells. If the enclosure fails, report the certified time interval and the term that exhausts the margin; failure of an upper bound is not evidence against doubling."
  }
}
