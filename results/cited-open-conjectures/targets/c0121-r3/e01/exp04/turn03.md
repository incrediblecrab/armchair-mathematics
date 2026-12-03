```python
from math import comb, gcd

# Stay in the proposed family, with s=0 and t=1. Take A=1-K,
# B=H-1, E=-r. The left h degree is K-1 or K, and the right
# degree is 0 or 1. Thus there are only three possible coefficients.
def search():
    best = {}
    counts = [0, 0, 0]
    for r in range(2, 65):
        for K in range(2, r+1):
            W0, W1 = comb(r,K), comb(r,K-1)
            for H in range(1, K):
                l, u = comb(K-1,H), comb(K-1,H-1)
                for D in range(r):
                    v, w = comb(r,D), comb(r,D+1)
                    x = v*l*(K*W0+W1)
                    y = v*((l+u)*W0+u*W1) + w*l*W1
                    z = w*u*W1
                    counts[0] += 1
                    if y*y >= x*z:
                        continue
                    counts[1] += 1
                    valley = y < min(x,z)
                    counts[2] += valley
                    g = gcd(gcd(x,y),z)
                    red = (x//g,y//g,z//g)
                    keys = [('first LC failure',(r,K,H,D))]
                    if valley:
                        keys += [('first strict valley',(r,K,H,D)),
                                 ('smallest literal valley',(max(x,y,z),r)),
                                 ('simplest reduced valley',(max(red),sum(red),r))]
                    for tag,key in keys:
                        if tag not in best or key < best[tag][0]:
                            best[tag] = (key,(r,K,H,D),
                                         (1-K,H-1,-H,D,-r,r-K-D),
                                         K-r-2,(x,y,z),red)
    print('slices, LC failures, strict valleys:',counts)
    for tag,(_,par,off,q,seq,red) in best.items():
        print(tag,'(r,K,H,D)',par,'(A,B,C,D,E,F)',off,
              'q_start',q,'actual coefficients',seq,'primitive triple',red,
              'LC deficit',seq[0]*seq[2]-seq[1]**2)
search()
```
