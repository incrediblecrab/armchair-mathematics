{
  "action": "deepen",
  "reason": "Changing thin offsets leaves every thick fiber parallel. Test two transverse thick-fiber directions instead. Both dimensions can grow while their interaction is controlled by a three-dimensional space, so an exact search need not enumerate the ambient flat lattice.",
  "hypothesis": {
    "idea": "Let A=F₂^s, B=F₂^t and D=F₂³. Take the vector matroid on the union of {(a,0,d): a∈A, d∈I} and {(0,b,d): b∈B, d∈J}, retaining shared columns only once. Start with I={1,2,4,7} and J={1,3,5,6}, using binary labels in D. Both sets span D, so the rank is s+t+3. Test balanced dimensions first, then vary t and the overlap I∩J independently.",
    "why": "The seed has a four-element projected circuit on one side and a triangle on the other. At their shared direction the fiber is A∪B, not a subspace. This changes flat incidences without relying on the offset-sum mechanism already tested.",
    "compute": "Sweep 2≤s,t≤7, then other spanning pairs I,J modulo GL(3,2). Encode a flat by the spans S₁,S₂ of its restrictions to the two sides. With D fixed pointwise, each side span has orbit data (dim(Sᵢ∩fiber space), proj_D Sᵢ, Sᵢ∩D). Enumerate side flats and retain a pair exactly when Sᵢ+(Sⱼ∩D) contains no new ground column on side i, in both directions. For retained pairs, lower-flat multiplicities factor into the two side containment counts. Use these in CH*=Z(−x); cross-check the compression by direct flat enumeration at s=t=2. For any apparent failure, report the explicit parameters and H*, with an exact Sturm count on the square-free part certifying a nonreal pair or a positive zero."
  }
}
