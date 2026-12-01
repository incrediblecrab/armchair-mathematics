```python
from dual_search import *
from math import prod
from pathlib import Path
src2 = '''
# Union of projective spaces with a common projective subspace.
# k = vector-space dimension of the common part; a_i are private dimensions.
def book(k,aa):
    aa=tuple(sorted((q,a) for q,a in aa if a))
    if not aa: return (0,((2,k),)) if k else (0,())
    if len(aa)==1: return (0,((aa[0][0],k+aa[0][1]),))
    return (k,aa)
def brank(B):return B[0]+sum(a for q,a in B[1])
@lru_cache(None)
def blayers(B):
    k,aa=B
    out={}
    for t in range(k+1):
        for v in product(*(range(a+1) for q,a in aa)):
            C=book(t,[(q,s) for (q,a),s in zip(aa,v)]) if any(v) else book(0,[(aa[0][0],t)])
            m=(gauss(k,t,aa[0][0]) if k else 1)*prod(gauss(a,s,q)*q**((k-t)*s) for (q,a),s in zip(aa,v))
            out[C]=out.get(C,0)+m
    return tuple(out.items())
@lru_cache(None)
def bF(B):
    r=brank(B)
    if not r:return [1]
    a=[]
    for k,m in blayers(B):
        d=r-brank(k)
        if d:add(a,seg(bF(k),d+1),(-1)**(d+1)*m)
    return a
def bH(B,r):
    a=[]
    for k,m in blayers(B):
        d=r-brank(k)
        if d>0:add(a,seg(bF(k),d),(-1)**(d+1)*m)
    return a
'''
Path('book_search.py').write_text('from dual_search import *\nfrom math import prod\n'+src2)
exec(src2)
best=(10**10,None)
def chk(B):
    global best
    for r in range(5,brank(B)+1):
        h=bH(B,r); g=gamma(h)
        if bad(g):
            print("CANDIDATE",B,r,h,g,flush=True)
            return True
        if len(g)==3:
            z=g[1]**2/(g[2]*g[0])
            if z<best[0]: best=(z,(B,r))
    return False
def go():
    for q in [2,8,128,1024]:
        for k in range(0,6):
            for parts in [(1,1),(2,2),(4,4),(1,2,3),(1,1,1,1,1),(2,2,2,2),(1,1,2,2),(2,3,5),(1,4,5)]:
                if chk(book(k,[(q,a) for a in parts])):return
        for parts in [(2,3),(3,4),(4,4),(1,2,3),(2,2,2,2)]:
            for qs in product([2,q],repeat=len(parts)):
                if chk(book(1,zip(qs,parts))):return
go()
print('best quadratic ratio (failure <4)',best)
```
