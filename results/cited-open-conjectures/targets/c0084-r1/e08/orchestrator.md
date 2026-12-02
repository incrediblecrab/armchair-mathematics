{
  "action": "deepen",
  "reason": "In E₇ a second flag bound erased some detectors. In E₈ there are 561 pairs with only one detector to erase, and adding the node-8 flag doubles the quotient from 6,720 to just 13,440 elements. This makes the test exhaustive.",
  "hypothesis": {
    "idea": "In Bourbaki E₈, take J=S−{7,8}. For each old J∪{8}-maximal top W, test the shortened top w=Ws₈. The second bound may reduce the sole detector's defect to zero while leaving a positive witness above the start.",
    "why": "Node 8 commutes with every generator in J, so W and Ws₈ are the two J-maximal representatives over the old quotient point. For v≤w, let C(v) count reflections t with tv≤W but tv≰w. Then q_w(v)=q_W(v)+1−C(v). Thus an old zero start stays zero exactly when C(v)=1, and an old defect-one detector becomes zero exactly when C(v)=2.",
    "compute": "Start with W=s₇w₀ and both lifts of the old start of weight 2ω₆−3ω₇, then test the other single-detector pairs. Exhaust all shortened tops and all starts, including those not previously eligible. Count all 120 reflections for degrees; require J-maximality only for detectors. Propagate positive witnesses down quotient covers. For any failure, return reduced words for x,w,z, their exact degrees, and the complete list of upward J-maximal neighbors below w with their degrees."
  }
}
