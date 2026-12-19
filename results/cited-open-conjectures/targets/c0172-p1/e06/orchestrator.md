{
  "action": "deepen",
  "reason": "On seed 12030002, testing component {9,11} leaves only BC in the even/even rectangle. BC is one rim type, not one coloring. Changing the triangulation near the other component offers a way to eliminate all BC witnesses that adding guards to the same faces cannot.",
  "hypothesis": {
    "idea": "Fill both holes with guarded length-two paths. Keep the rims and the stars of 9 and 11 fixed, and search for diagonal flips near {0,1,3,4,5,6,17,18} that destroy BC without introducing another even/even type.",
    "why": "The two components behaved differently on this specific seed, so it supplies both a target and a control: the unmodified graph must still admit BC.",
    "compute": "Start with compatible sets of legal interior flips. For each surviving four-color map, discard every flip choice on which that same map still meets the neighborhood bound at every vertex, using the degrees after the flips. Search unrestricted maps, not just BC: preserving the two stars need not preserve their projected support. For any apparent obstruction, output the final facial walks, verify simplicity and triangular bounded faces, and independently certify that the unrestricted coloring count is zero."
  }
}
