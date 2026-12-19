{
  "action": "deepen",
  "reason": "At k=6, the six-exclusive case without a shared neighbor cleared within two rounds. Test whether a shared neighbor actually saves the robber once the cop at v can move. This forces any proposed escape inside H to be compatible with escapes through additional gateways from the same robber position.",
  "hypothesis": {
    "idea": "Three cops can clear the touched-component profiles with six exclusives and shared neighbors by choosing whether to keep v occupied or replace its guard with one at x or y.",
    "why": "Let Z=M_x∩M_y. From (v,x,y) with safe robber r in H, suppose legal moves x→p and y→q cover (N[r]∩H)∖Z. Keeping v occupied forces a reply in Z. Moving v→x instead covers Z, so the reply must be a gateway outside H adjacent to r and missed by x,p,q. Moving v→y requires such a gateway missed by y,p,q. All three witnesses must coexist for the same r,p,q, though the two exterior witnesses may coincide.",
    "compute": "Test the (2,4) and (3,3) exclusive splits first. For each touched-component survivor, enumerate covering move pairs and jointly realize their required replies, pruning on induced P₆. Retain profiles with no covering pair; apply the same three guard choices in round two rather than treating a first reply as indefinite evasion. Verify any resulting candidate by an induced-P₆ check and the unrestricted three-cop fixed point."
  }
}
