SUCCESS: 1 epochs, 2 sandbox runs.

LOG:
The report gives two exact candidates against the conjecture that alternating received words maximize deletion posterior entropy. Neither would refute the historical statement that Atashpendar et al. described the conjecture; checking that attribution requires the cited source. Neither tests constant-word minimality or insertion entropy.

For a received word w, set Q(w)=product of e(w,x)^e(w,x) over transmitted words x with e(w,x)>0. Then log2 Q(w)=Phi_D,k(w), so H_D,k(y)>H_D,k(A_n) if and only if Q(y)/Q(A_n)<1. The report counted embeddings by inserting bits in every gap for k rounds, retaining path multiplicities and dividing final counts by k!. This divisor is exact: each embedding leaves k omitted positions, which can be inserted in any order.

The tested family was y=A_m concatenated with reverse(A_m), creating one doubled bit at the midpoint. For k=3 it lost to A_(2m) at m=2,4,8,16 and won at m=32,64. These are sampled values, not a proof of a first winning length. The m=32 certificate below is the priority for independent verification because it uses only three deletions.

For k=4 the family lost at every m=1 through 11 and won at every m=12 through 16. The shorter witness is y=(01)^6(10)^6 versus A_24=(01)^12, with Z=16*C(28,4)=327600. Its reported Q(y)/Q(A_24) is (3^62466 * 5^4245 * 7^10220 * 13^14235 * 17^102 * 19^722 * 193^193)/(2^58060 * 23^20700 * 31^1953 * 47^4136 * 71^1704 * 73^146). The reported numerator and denominator bit lengths are 195180 and 195730, respectively. The next step is to reproduce the three-deletion ratio by the direct omitted-position count below, independently of the report's insertion-order method.
