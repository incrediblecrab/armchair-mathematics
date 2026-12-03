REPORT:

**The order-17 protected-cell insertion family is excluded.** No matrix satisfies the stated requirements, so there is no candidate digraph to certify. This does not exclude other order-17 constructions or settle the \((3,3)\)-vertex question.

The insertion forces 15 old high-high entries besides the protected cell. Each needs a rectangle in which it is the sole entry and whose side sizes sum to 15. Such a rectangle uses 13 zeros across the entry’s two endpoint lines. Each high line has only 12 zeros, and witnesses sharing that endpoint cannot reuse them.

The resulting forest and leaf bounds left **5,693 inequivalent marked forests**. Local witness packing eliminated every shape of the three remaining low-low entries except a matching. For that shape, 3,708 forests lacked an individual rectangle for at least one entry, and 1,978 more failed joint packing. Only **7** survived, forming **4** classes up to transposition.

All four final SAT instances were **UNSAT**. An independent encoding used actual rectangle memberships and omitted both mixed-block perfect-matching requirements; it still derived a contradiction in every class. A separate unit-propagation checker verified all four proofs through the empty clause. The obstruction is therefore already in realizing the 15 witnesses in one matrix, before choosing a matching to contract.
