```python
from itertools import permutations
from functools import cache
from fractions import Fraction
from math import comb

@cache
def B(n, r):
    return comb(n, r) if 0 <= r <= n else 0

def packed_H(a, b, c):
    # Coefficients in C are packed into base 2^w. Even the total
    # coefficient mass is < 2^w, so additions cannot carry across slots.
    size = ((3**(a+b+c)).bit_length()+7)//8
    w = 8*size
    P = {(i,j): B(a,i)*B(i,j) for i in range(a+1) for j in range(i+1)}
    for _ in range(b):
        Q = P.copy()
        for (i,j), v in P.items():
            Q[i,j+1] = Q.get((i,j+1),0) + v + (v << w)
        P = Q
    for _ in range(c):
        Q = {}
        for (i,j), v in P.items():
            z = v << w
            Q[i,j] = Q.get((i,j),0) + v + z
            Q[i+1,j] = Q.get((i+1,j),0) + z
        P = Q
    for (i,j), v in P.items():
        raw = v.to_bytes(size*(b+c+1), "little")
        yield i, j, [int.from_bytes(raw[t:t+size],"little")
                     for t in range(0,len(raw),size)]

def direct_H(a,b,c,i,j,k):
    # Independently extract A, then B, from the three Ptolemy factors.
    return sum(B(a,u)*B(c,i-u)*B(u,j-v)*B(b,v)*B(c-i+u+v,k-i+u)
               for u in range(max(0,i-c),min(i,a)+1)
               for v in range(max(0,j-u),min(b,j)+1))

def fixed(a,b,c,i,j,k,r,d,s):
    return (j-k-a+r, k-i-b+d, i-j-c+s, -i, -j, b+c-s)

def exact_row(a,b,c,i,j,k0,r0,d0,s):
    return [direct_H(a,b,c,i,j,k)*B(i,r0+k-k0)*B(j,d0+k0-k)*B(k,s)
            for k in range(b+c+1)]

def check_row(vals):
    descent = False
    for x,y in zip(vals, vals[1:]):
        if descent and x < y:
            return False
        descent |= x > y
    return all(m*m >= l*r for l,m,r in zip(vals,vals[1:],vals[2:]))

for D in (8,16,32):
    total_rows = [0]*3
    total_triples = [0]*3
    total_hrows = total_htriples = total_hbad = interior_triples = 0
    worst = (Fraction(0),None)
    for a,b,c in permutations((1,D,2*D)):
        mass = points = adj = 0
        best_n, best_d, at = 0,1,None
        target = ((2*a+c+1)//3, (a+2*b+1)//3, (b+2*c+1)//3)
        seen = False
        for i,j,H in packed_H(a,b,c):
            pos = [k for k,h in enumerate(H) if h]
            assert pos and len(pos) == pos[-1]-pos[0]+1, ("H gap",a,b,c,i,j,H)
            total_hrows += 1
            mass += sum(H)
            r,d = i//2,j//2
            # At center k, the factors binom(i,r),binom(j,d) both
            # attain their maximal neighbor ratio at a middle index.
            # The remaining factor binom(k,s) has ratio <= 1, attained
            # at s=0. These three maxima are simultaneously attainable.
            bn = r*(i-r)*d*(j-d)
            bd = (r+1)*(i-r+1)*(d+1)*(j-d+1)
            for k in pos:
                mx,my = (j+1)*(k+1),(i+1)*(k+1)
                total_rows[0] += mx
                total_rows[1] += my
                total_triples[0] += mx*max(0,i-1)
                total_triples[1] += my*max(0,j-1)
                points += (i+1)*mx
                if k < pos[-1]:
                    adj += i*j*(k+1)
                if pos[0] < k < pos[-1]:
                    n0,d0 = H[k-1]*H[k+1], H[k]**2
                    total_htriples += 1
                    total_hbad += n0>d0
                    if bn:
                        total_triples[2] += (i-1)*(j-1)*k
                        n1,d1 = n0*bn,d0*bd
                        if n1*best_d > best_n*d1:
                            best_n,best_d,at = n1,d1,(i,j,k)
                        if n1>d1:
                            vs = exact_row(a,b,c,i,j,k,r,d,0)
                            print("LC HIT", (a,b,c),"p69",fixed(a,b,c,i,j,k,r,d,0),
                                  "q center",-k,"increasing q",vs[k-1:k+2][::-1],
                                  flush=True)
                            raise SystemExit
            if (i,j) == target[:2]:
                k0 = target[2]
                s = k0//2
                vs = exact_row(a,b,c,i,j,k0,r,d,s)
                assert vs == [h*B(i,r+k-k0)*B(j,d+k0-k)*B(k,s)
                              for k,h in enumerate(H)]
                assert vs[k0] and check_row(vs), ("target failure",a,b,c,target,vs)
                interior_triples += sum(l>0 and z>0 for l,z in zip(vs,vs[2:]))
                seen = True
        assert seen and mass == 3**(a+b+c)
        # Each p69 row is an intersection of integer intervals:
        # H support, 0<=r<=i, 0<=d<=j, and k>=s. Hence
        # points minus occupied adjacencies counts its components/rows.
        total_rows[2] += points-adj
        i,j,k = at
        vs = exact_row(a,b,c,i,j,k,i//2,j//2,0)
        flanks = tuple(vs[k-1:k+2][::-1])
        ratio = Fraction(best_n,best_d)
        assert Fraction(flanks[0]*flanks[2],flanks[1]**2) == ratio and check_row(vs)
        if ratio > worst[0]:
            worst = (ratio,((a,b,c),fixed(a,b,c,i,j,k,i//2,j//2,0),-k,flanks))
        print("powers",(a,b,c),"exact global p69 max",ratio,flush=True)
    print("D",D,"nonempty rows p03,p36,p69",total_rows,"positive-flank triples",
          total_triples,"H rows, H triples, H LC failures",
          (total_hrows,total_htriples,total_hbad),"direct interior triples",interior_triples)
    print("D",D,"worst p69 (ratio; powers, fixed, q, coefficients)",worst,flush=True)
```
