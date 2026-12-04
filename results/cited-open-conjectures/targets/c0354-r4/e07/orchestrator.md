{
  "action": "deepen",
  "reason": "The four-bit trace reduction can settle the entire slack-four case with only 276 finite parameter checks. The key is that any trace contributing a quadratic weight forces the whole family into a single product; only affine scores need searching.",
  "hypothesis": {
    "idea": "Every family at n=p+q+4 is bounded by the best product. By complementation assume p≥q.",
    "why": "For a trace u with budgets A+B=2, adding its two self-tests forces H(u,u)=|u| and |u|=2A. Thus u consists of 2A ones followed by 2B zeros. Against any trace v, H(u,v) counts the ones in its first 2A positions. The two pair tests therefore require at most A holes in the first p+2A coordinates and at most B ones in the last q+2B coordinates: the entire table lies in that split product. If no such row occurs, each of the 16 traces weighs at most 1+p. For p≥24, the endpoint product L(p+4,2) already exceeds 16(1+p), since twice the difference is p²−23p−10.",
    "compute": "Enumerate compatible tables using only budgets (0,0), (1,0), (0,1), and retain their distinct affine scores. For each of the 276 pairs 1≤q≤p≤23, compare the largest score with the exact split maximum M. Report scores or table counts sufficient to reproduce the comparison. If a score exceeds M, output the winning trace table, its exact cardinality, its pairwise threshold certificate, and M."
  }
}
