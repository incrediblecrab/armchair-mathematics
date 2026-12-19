```python
from functools import lru_cache
from itertools import product
from math import comb

# Certify the exceptional clique rows from turn 4 on the whole parameter cone,
# not just the residual triples. All polynomial evaluations use Python integers.
def certify(s, canonical, exceptions):
    m = s // 2
    labels = [(i,j) for i in range(m+1) for j in range(m+1-i)]
    @lru_cache(None)
    def values(a,b):
        p,q = 2+a,2+a+b
        w = [comb(p,i)*comb(q,j) for i,j in labels]
        z = [comb(a,i)*comb(b,j) for i,j in labels]
        return ([sum(h*k for h,k in zip(row,w)) for row in canonical],
                [sum(h*k for h,k in zip(row,z)) for row in exceptions])

    rays = [(1,0),(1,1),(1,2),(1,3),(0,1)]
    def test(e, left, right, u, v, free_u, free_v):
        # On the tile, compute all forward differences of R_i - E in the
        # free coordinates. Nonnegative coefficients give an exact upper bound.
        columns = []
        for i,j in labels:
            if (i and not free_u) or (j and not free_v):
                continue
            col = [0]*len(canonical)
            for k,l in product(range(i+1),range(j+1)):
                a = (u+k)*left[0] + (v+l)*right[0]
                b = (u+k)*left[1] + (v+l)*right[1]
                R,E = values(a,b)
                c = (-1)**(i-k+j-l)*comb(i,k)*comb(j,l)
                for h in range(len(R)):
                    col[h] += c*(R[h]-E[e])
            columns.append(col)
        return next((h for h in range(len(canonical)) if all(c[h]>=0 for c in columns)),None)

    for e in range(len(exceptions)):
        for left,right in zip(rays,rays[1:]):
            assert left[0]*right[1]-left[1]*right[0] == 1
            def tiles(K):
                for u,v in product(range(K+1),repeat=2):
                    yield u,v,u==K,v==K
            for K in (0,1,2,3,4,6,8,12,16,24):
                winners = [test(e,left,right,*tile) for tile in tiles(K)]
                if None not in winners:
                    print("s,row,cone,K:",s,e,left,right,K,"winners",winners if K<=4
                          else {h:winners.count(h) for h in set(winners)})
                    break
            else:
                bad = [tile for tile,h in zip(tiles(K),winners) if h is None]
                print("uncertified",s,e,left,right,"tiles",bad[:8])
                for u,v,fu,fv in bad[:8]:
                    a,b = u*left[0]+v*right[0],u*left[1]+v*right[1]
                    R,E = values(a,b)
                    if E[e]>max(R):
                        print("actual excess over deleted products",2+a,2+a+b,E[e],R)
                        break

certify(5, [[22,10,1,0,0,0],[18,6,0,6,1,0],[22,0,0,10,0,1]],
        [[45,9,0,15,1,2]])
certify(7, [[84,44,14,1,0,0,0,0,0,0],[66,30,6,0,22,10,1,0,0,0],
            [66,22,0,0,30,10,0,6,1,0],[84,0,0,0,44,0,0,14,0,1]],
        [[198,63,9,0,92,17,1,25,2,3],[180,60,10,0,97,19,1,28,2,3],
         [178,57,10,1,91,16,1,22,1,1]])
```
