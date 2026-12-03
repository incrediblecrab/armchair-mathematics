REPORT:

**No counterexample: the shared-edge construction satisfies Conjecture 1.4 for every pair of caps tested.** This covers all \(2^{30}=1,073,741,824\) ordered specifications with mandatory wheel guards: five diagonal choices and ten optional collar guards per cap. The same certificates cover all \(2^{40}\) specifications when each of the ten wheel guards across the two caps is optional. The hypothesis is dead for this grid; the general conjecture remains open.

The key finding is that the grid stars do not need help from either cap. After normalizing the shared endpoints \((2,2),(3,2)\) to colors \(0,1\), **98 of 400** pairs of labeled, properly colored rim words extended to a grid coloring in which every grid vertex already met its **final** threshold using grid neighbors alone. Just three of those colorings covered all \(32^2=1,024\) ordered diagonal pairs:

| Grid colors, rows \(y=0,\ldots,4\), increasing \(x\) | First cap support | Second cap support | Newly covered pairs |
|---|---:|---:|---:|
| `0231220/0102013/2301300/2121021/0011031` | `f7e7dff3` | `f7e7dff3` | 676 |
| `0131220/0202013/2301300/2123021/0011031` | `fb7ffd2f` | `ddbdfbfd` | 276 |
| `0130220/0212013/2301300/2123121/0010031` | `ffdb2eff` | `aefef7df` | 72 |

In each hexadecimal support, bit \(d\) certifies diagonal pattern \(d\). Index outer vertices \(O_i\) in the stated offset order and inner vertices \(I_i\) correspondingly, modulo five. Bit \(i\) of \(d\) selects \(O_{i+1}I_i\) if set and \(O_iI_{i+1}\) otherwise. Each certified extension makes all 15 cap triangles rainbow and satisfies all six interior stars **before** guards are inserted. Thus any selected guard can receive its triangle’s missing color: it sees three colors, and no existing star loses a color. For each of the 1,024 diagonal pairs, the union of the grid and both cap masks was checked against the reconstructed final open neighborhoods with no guards and with all guards.

**Explicit certificate:** use the first grid row of the table and \(d=0\) in both caps. The first inner rim is `32132` with hub `0`; the second is `23023` with hub `1`. With all guards inserted and colored by the missing-color rule, exactly **2 vertices see two colors, 67 see three, and 8 see four**. The two seeing two colors are the degree-two grid corners \((6,0)\) and \((0,4)\).
