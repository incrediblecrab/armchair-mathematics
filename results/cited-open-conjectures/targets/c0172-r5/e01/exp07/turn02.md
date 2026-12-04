```python
from tempfile import NamedTemporaryFile
src = r'''
from itertools import product
from functools import lru_cache as cache
from collections import Counter

# Sector i is the disk quadrilateral (hub, s_i, t_i, s_{i+1}).
# V runs a path from s_i to s_{i+1} guarded by hub,t_i.
# H runs a path from hub to t_i guarded by s_i,s_{i+1}.
# Each digit marks either, both, or neither guard face of one path edge.
# Independently cap the angular gap (t_{i-1},s_i,t_i): '-' leaves it open;
# B adds the tip-tip edge; E also puts a degree-two ear on that edge;
# F instead marks the new triangular face; D adds both the ear and the mark.
# A marked one-edge H is a radial cap R: its mark forces hub != t_i.
C=range(4)
bit=(1,2,4,8)
sat=tuple(15 if x.bit_count()>=3 else x for x in range(16))
def J(x,y): return sat[x|y]

def maximal(rows):
    keep=[]
    for r in sorted(set(rows),key=lambda q:(-sum(x.bit_count() for x in q),q)):
        if not any(all((x|y)==y for x,y in zip(r,a)) for a in keep):
            keep.append(r)
    return tuple(keep)

@cache(None)
def path(g,h,x,y,digits):
    if len(digits)==1:
        m=int(digits)
        if (m&1 and len({g,x,y})!=3) or (m&2 and len({h,x,y})!=3):
            return ()
        return maximal((sat[bit[x]|bit[y]|u],sat[bit[x]|bit[y]|v],
                        sat[bit[g]|bit[h]|bit[y]|u|v],sat[bit[g]|bit[h]|bit[x]|u|v])
                       for u in (bit if m&1 else (0,))
                       for v in (bit if m&2 else (0,)))
    return maximal((J(a,A),J(b,B),l,r)
                   for z in C
                   for a,b,l,k in path(g,h,x,z,digits[:-1])
                   for A,B,K,r in path(g,h,z,y,digits[-1:])
                   if J(k,K)==15)

@cache(None)
def wedge(o,d,s,t,z):
    if o=='V': return path(0,t,s,z,d)
    return tuple((a,b,l,r) for l,r,a,b in path(s,z,0,t,d))

@cache(None)
def gap(mode,p,s,t):
    # Return masks contributed to previous tip, current separator, current tip.
    if mode=='-': return ((0,0,0),)
    ear=mode in 'ED'
    mark=mode in 'FD'
    if (ear and p==t) or (mark and len({p,s,t})!=3): return ()
    return maximal((sat[bit[t]|u|v],u,sat[bit[p]|u|v])
                   for u in (bit if mark else (0,))
                   for v in (bit if ear else (0,)))

@cache(None)
def moves(tile,s,p):
    o,d,mode=tile
    out=[]
    for z,t in product(C,repeat=2):
        rows=maximal((a,J(b,B),J(l,L),r,P)
                     for a,b,l,r in wedge(o,d,s,t,z)
                     for P,L,B in gap(mode,p,s,t))
        out.extend((z,t,*row) for row in rows)
    return tuple(sorted(out,key=lambda q:-sum(x.bit_count() for x in q[2:])))

def closes(word):
    n=len(word)
    assert n>=3
    # t_i has exactly two neighbors only in this particular uncapped case.
    need=[2 if o=='V' and len(d)==1 and not(int(d)&2)
          and mode==word[(i+1)%n][2]=='-' else 3
          for i,(o,d,mode) in enumerate(word)]
    for s0,p0 in ((1,2),(1,1),(1,0),(0,1),(0,0)):
        @cache(None)
        def walk(i,s,p,S,P,h,S0,P0):
            if i==n:
                return (s==s0 and p==p0 and h==15 and J(S,S0)==15
                        and J(P,P0).bit_count()>=need[-1])
            for z,t,a,b,l,r,v in moves(word[i],s,p):
                if i==n-1 and (z!=s0 or t!=p0): continue
                if J(S,l)!=15 or J(P,v).bit_count()<need[i-1]: continue
                if walk(i+1,z,t,r,b,J(h,a),S0,P0): return True
            return False
        ok=any(walk(1,z,t,r,b,a,l,v) for z,t,a,b,l,r,v in moves(word[0],s0,p0))
        walk.cache_clear()
        if ok: return True
    return False

def necklaces(k,n):
    for w in product(range(k),repeat=n):
        if all(w<=w[i:]+w[:i] for i in range(1,n)): yield w
'''
with NamedTemporaryFile(mode='w',prefix='strip_transfer_',suffix='.py',delete=False) as f:
    f.write(src)
    print("Transfer module:",f.name,flush=True)
exec(src)
# Compare radial caps with the two incompatible fully marked path types.
alphabet=(('V','3','E'),('H','33','-'),('H','3','-'))
for n in range(3,9):
    tally=Counter()
    for w in necklaces(len(alphabet),n):
        ok=closes(tuple(alphabet[i] for i in w))
        tally[ok]+=1
        if not ok:
            print("REJECT",tuple(alphabet[i] for i in w),flush=True)
            break
    print("cyclic length",n,"necklaces by closed walk existence",dict(tally),flush=True)
    if tally[False]: break
```
