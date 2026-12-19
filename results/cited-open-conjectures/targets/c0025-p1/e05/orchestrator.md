{
  "action": "team",
  "reason": "The evidence favors the bound, but the 430 reconstructed records do not establish which maximal actions were covered. Three independent data sources can test omitted actions exactly; tables of marks in particular need no character-class fusion.",
  "hypothesis": {
    "idea": "A violation may occur at a maximal stabilizer omitted from the scan because its class fusion was unavailable.",
    "why": "An element fixes a coset exactly when its generated cyclic subgroup fixes that coset. A table of marks therefore gives an exact derangement proportion, not merely a matching bound.",
    "compute": "1. In GAP TomLib, scan maximal H in each available nonabelian simple G. For each conjugacy representative of cyclic subgroups C, let m(H,C) be the number of C-fixed cosets of H. Sum phi(|C|)/(|C| m(C,C)) over C with m(H,C)=0; the denominator is |N_G(C)|. 2. Independently scan actual CTblLib primitive coset characters, summing 1/|C_G(x)| over their zero classes. 3. Use explicit primitive permutation representations for actions missing from both scans, weighting fixed-point-free class representatives by class size. Record group and stabilizer identifiers, not just degrees; verify any strict violation by a second method and publish its full missing-class or cyclic-subgroup sum."
  }
}
