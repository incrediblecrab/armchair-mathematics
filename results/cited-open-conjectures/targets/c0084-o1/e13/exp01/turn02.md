```python
from pathlib import Path

# Rebuild the missing primitive automata. Use unique normal forms for the
# amalgam I2(3) *_{<b>} I2(4), so equality of tracks is group equality.
src = r'''
from collections import defaultdict, Counter
from functools import lru_cache
import numpy as np

# Normal form: alternating nonempty minimal right <b>-coset blocks,
# followed by E0 or E1. PAD is used only after the terminal token.
PAD,E0,E1=0,6,7
text=("", "a","ba","c","bc","cbc","","b")
wt=tuple(map(len,text))
def typ(h): return 1 if h in (1,2) else 2 if h in (3,4,5) else 0
def local(f,u):
    sign,off=1,0
    for s in u:
        off=(off+sign*(s!='b'))%(3 if f==1 else 4)
        sign=-sign
    return sign,off
inv={}
for f,hs in [(1,(0,1,2)),(2,(0,3,4,5))]:
    for h in hs:
        for b in (0,1):
            inv[f,local(f,text[h]+'b'*b)]=(h,b)
def norm(u):
    p=[]; b=0
    for s in u:
        if s=='b':
            b^=1; continue
        f=1 if s=='a' else 2
        old=p.pop() if p and typ(p[-1])==f else 0
        h,b=inv[f,local(f,text[old]+'b'*b+s)]
        if h: p.append(h)
    return tuple(p),b

# Inverse of suffix normalization: b^carry times the high suffix must
# give the low suffix. d is its remaining required length loss.
@lru_cache(None)
def suf(c,d,l):
    if l in (E0,E1):
        h=E0+((l-E0)^c)
        if wt[h]-wt[l]==d: return h,-1,0
    if 1<=l<=5:
        for h in range(1,6):
            if typ(h)!=typ(l): continue
            r,b=inv[typ(h),local(typ(h),'b'*c+text[h])]
            if r==l:
                v=d-wt[h]+wt[l]
                if v in ((-1,1) if b else (0,)): return h,b,v
    return None

def cores(k):
    rules=set()
    def rec(p,u):
        for h in range(1,6):
            if p and typ(h)==typ(p[-1]): continue
            v=u+text[h]
            if len(v)>k+4: continue
            t=p+(h,)
            for j in range(len(v)):
                rs,b=norm(v[:j]+v[j+1:])
                if len(rs)>1: continue
                r=rs[0] if rs else 0
                d=k-len(v)+wt[r]
                if d in ((-1,1) if b else (0,)): rules.add((t,r,b,d))
            rec(t,v)
    rec((),'')
    return sorted(rules)

# Why k+4 suffices: after deleting in a block, if its value is in
# <b>, merge the adjacent blocks of the same factor on either side.
# Continue only while the result is in <b> and there are two sides.
# The resulting core has normal form r b^c, |r|<=3. At a left
# boundary a remaining right suffix is normalized with carry c; at a
# right boundary combine c with the terminal token. Left multiplication
# of the suffix by b changes its length by exactly one. Consequently
# an actual deletion of loss k has a core of length at most k+3+1.
# Conversely every accepted rule deletes an actual letter, and both
# input tracks are independently required to have canonical block types.
def dom(last,h):
    if last==3: return 3 if h==PAD else -1
    if h in (E0,E1): return 3
    if 1<=h<=5 and typ(h)!=last: return typ(h)
    return -1

def minimize(T,F,start=0):
    T=np.asarray(T,dtype=np.int32); F=np.asarray(F,dtype=np.int32)
    _,c=np.unique(F,return_inverse=True)
    c=c.astype(np.int32).reshape(-1)
    while True:
        keys=np.column_stack((c,c[T]))
        _,reps,nc=np.unique(keys,axis=0,return_index=True,return_inverse=True)
        nc=nc.astype(np.int32).reshape(-1)
        if len(reps)==int(c.max())+1: break
        c=nc
    return nc[T[reps]],F[reps],int(nc[start])

def reflection(k):
    begin=defaultdict(set)
    pre=(-2,0,())
    for t,r,c,d in cores(k):
        if r:
            begin[t[0],r].add((c,d,t[1:]))
        else:
            for l in range(1,8):
                out=suf(c,d,l)
                if out:
                    h,b,v=out
                    begin[t[0],l].add((b,v,t[1:]+(h,)))
    if k==1: begin[E1,E0].add((-1,0,()))
    for h in range(1,6): begin[h,h].add(pre)
    def advance(st,h,l):
        c,d,p=st
        if c==-2: return begin.get((h,l),())
        if c==-1:
            if l!=0 or h!=(p[0] if p else 0): return ()
            return ((-1,0,p[1:]),)
        o=suf(c,d,l)
        if not o: return ()
        j,b,v=o
        if h!=(p[0] if p else j): return ()
        return ((b,v,(p+(j,))[1:]),)
    init=(0,0,frozenset((pre,))); states=[init,None]; ids={init:0,None:1}
    T=[];F=[]
    for key in states:
        row=[1]*64
        if key is not None:
            a,b,S=key
            F.append(int(a==b==3 and (-1,0,()) in S))
            for h in range(8):
                ah=dom(a,h)
                if ah<0: continue
                for l in range(8):
                    bl=dom(b,l)
                    if bl<0: continue
                    ss=frozenset(j for st in S for j in advance(st,h,l))
                    if not ss: continue
                    sk=(ah,bl,ss)
                    if sk not in ids: ids[sk]=len(states); states.append(sk)
                    row[h*8+l]=ids[sk]
        else: F.append(0)
        T.append(row)
    return minimize(T,F)

def read(D,u,v):
    T,F,s=D
    for i in range(max(len(u),len(v))):
        s=T[s,(u[i] if i<len(u) else 0)*8+(v[i] if i<len(v) else 0)]
    return int(F[s])

def save(name,D):
    T,F,s=D
    np.savez_compressed(name,T=T,F=F,s=s)
def load(name):
    with np.load(name+'.npz') as f: return f['T'],f['F'],int(f['s'])
'''
Path("six_core.py").write_text(src)
exec(src)
for k in (1,3,5):
    D=reflection(k)
    save('six_ref'+str(k),D)
    print("loss, core rules, minimized states:",k,len(cores(k)),len(D[0]),flush=True)

# Compare every accepted pair, including false-positive checks, to
# direct deletion in a reduced word. Token count, not letter length,
# is the synchronization clock; corank always uses actual letter lengths.
names=[[] for _ in range(12)]
def gen(p,u):
    for b in (0,1):
        if len(u)+b<len(names): names[len(u)+b].append((p+(E0+b,),u+'b'*b))
    for h in range(1,6):
        if (not p or typ(p[-1])!=typ(h)) and len(u)+wt[h]<len(names):
            gen(p+(h,),u+text[h])
gen((),'')
for k in (1,3,5):
    D=load('six_ref'+str(k)); counts=Counter()
    for n in range(k,len(names)):
        for y,u in names[n]:
            good=set()
            for j in range(n):
                p,b=norm(u[:j]+u[j+1:])
                if sum(wt[h] for h in p)+b==n-k: good.add(p+(E0+b,))
            got={x for x,_ in names[n-k] if read(D,y,x)}
            assert got==good,(k,y,good^got)
            counts['pairs']+=len(names[n-k]); counts['edges']+=len(got)
    print("oracle",k,dict(counts),flush=True)
```
