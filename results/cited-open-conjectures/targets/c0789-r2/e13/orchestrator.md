{
  "action": "deepen",
  "reason": "At s=15, only two deletion sets in QR(128) have been tested. The entire family is within reach: triple transitivity on unordered triples reduces the search to at most C(125,4) marked sets before orbit deduplication, and a single deficient exterior pair can reject a candidate.",
  "hypothesis": {
    "idea": "Some seven-point deletion set H and Fano plane on H select enough weight-20 words from QR(128) to contain a signable (121,16,2) biplane.",
    "why": "Each exterior pair lies in exactly 1,330 shell words before filtering. Indexing those words by their intersection with H lets one pair screen all 30 Fano planes at once, without solving an exact-cover problem for each plane.",
    "compute": "Enumerate H containing {∞,0,1}, deduplicating under PSL(2,127) by normalizing each of its 35 triples. For each exterior pair, retain a Fano choice only if at least two words through the pair meet H in a complement of one of its lines. For survivors, select projected blocks covering every exterior pair exactly twice and test each resulting support's binary signing equations. A positive certificate must give the lifted 242×242 incidence matrix A, verify every row and column sum is 16, and verify AAᵀ=15I+J−P for a fixed-point-free involution P. If exhausted, report orbit and survivor counts and exclude only this QR family."
  }
}
