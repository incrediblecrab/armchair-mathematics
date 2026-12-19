REPORT:
**Conjecture 5.5 is false for \(k=4\).** The proposed word works. The displayed deletion has one typo: its final entry should be \(7\), obtained by standardising the original \(8\).

Let \(R=(9,11,13,10,12,14,8)\) and \(L=(2,4,6,1,3,5,7)\), and let \(B^-\) omit the last index of \(B\). Starting from the identity in \(S_{15}\), apply \(R^3R^-(7,8)L^3L^-\) from left to right, with index \(i\) swapping positions \(i\) and \(i+1\). After \(R^3R^-\), the last eight entries are \((14,15,13,12,11,10,9,8)\). The swaps \(7,8\) make the first eight entries \((1,2,3,4,5,6,14,15)\), and \(L^3L^-\) then gives
\[
w=(15,14,6,5,4,3,1,2,7,13,12,11,10,9,8).
\]
Each generator \(s_1,\ldots,s_{14}\) occurs exactly four times: the middle swaps supply the omitted \(7\) and \(8\). The word has length \(56\), equal to \(\operatorname{inv}(w)=14+13+14+15=56\), so it is reduced and \(w\) is weak 4-boolean.

Deleting the ninth entry, \(7\), and standardising gives
\[
w'=(14,13,6,5,4,3,1,2,12,11,10,9,8,7).
\]
The leading entries contribute \(13+12\) inversions. The block \((6,5,4,3,1,2)\) contributes \(\binom62-1=14\), the descending tail contributes \(\binom62=15\), and there are no inversions between those two blocks. Thus every reduced word for \(w'\) has length **\(54>4\cdot13=52\)**. Some generator must occur at least five times, so \(w'\) is not weak 4-boolean.
