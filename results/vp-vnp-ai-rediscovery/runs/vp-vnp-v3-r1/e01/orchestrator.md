{
  "action": "team",
  "reason": "The statement resembles the open VP–VNP problem, so first distinguish genuine circuit complexity from artifacts of the formal definitions.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Pursue three lines: prove `VP F ⊆ VNP F`; derive the variable and degree bounds for every VNP family; audit Boolean summation in characteristic two for a possible collapse.",
    "why": "The first two lemmas would isolate circuit size as the only possible obstruction to VP membership. Characteristic two merits a separate check because Boolean summation then cancels every monomial missing a witness variable.",
    "compute": "For inclusion, take `r n = 0` and rename every gate by `Sum.inl`. For the bounds, use the witness family's cardinality bound and show Boolean specialization and finite summation do not increase total degree. In characteristic two, compute the Boolean sum of a monomial and check what extracting the surviving terms costs in gates."
  }
}
