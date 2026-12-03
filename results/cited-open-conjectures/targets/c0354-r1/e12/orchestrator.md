{
  "action": "extremes",
  "reason": "At odd slack \(s=4h+3\), two neighboring optimal cuts tie to leading order as \(p=q=t\) grows. There is a compatible pair of profiles that matches the entire leading term of the best product without belonging to either canonical cut. Lower-order terms can therefore decide the comparison.",
  "hypothesis": {
    "idea": "Set \(k=2h+1\), \(n=2t+4h+3\), and write \(z_a=1^a0^{s-a}\) in prefix order. Force the two profiles \((h,z_{2h+1},h+1)\) and \((h+1,z_{2h+2},h)\), then optimize their common compatible neighborhood. Start with \(h=3\) (slack 15), then \(h=4\) (slack 19).",
    "why": "For this pair both compatibility inequalities hold with equality: the intersection statistic and the omission statistic are each \(2h+1\). Their combined weight is exactly \(2\\binom{t}{h}\\binom{t}{h+1}\). No profile has \(u+v>k\), and this combined weight matches the degree-\(k\) contribution of the balanced product. Thus this exchange has no leading-order deficit to overcome.",
    "compute": "Search by descending degree \(u+v\), first maximizing the degree-\(k-1\) coefficient among compatible extensions and retaining ties before descending further. The first search is small: self-compatibility at degree \(k-1\) implies \(|z|-D(z,z)\\le1\). Compare each constructed clique's exact weight polynomial against the Katona benchmark over all splits, also checking finite integer \(t\) even if the eventual difference is negative. For any strict win, output \(h,t\), the explicit profile list or membership rule, every compatibility check, and the exact cardinality and product maximum."
  }
}
