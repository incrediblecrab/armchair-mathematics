```python
from pathlib import Path
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import json
import numpy as np

@lru_cache(None)
def tables(h):
    pw = 3**np.arange(h)
    d = (np.arange(3**h)[:,None]//pw % 3).astype(np.int16)
    add = np.zeros((3**h,3**h),np.int16)
    for j in range(h):
        add += ((d[:,j,None]+d[None,:,j])%3*pw[j]).astype(np.int16)
    return pw,d,d.sum(axis=1),add

def rebuild():
    # Turn 2 excluded all profiles except these four. Rebuild their actual
    # marked representatives if the previous run's file is unavailable.
    profiles = [(6,6,0),(7,4,1),(8,2,2),(9,0,3)]
    @lru_cache(None)
    def sym(h):
        pw,d,_,_ = tables(h)
        pp = list(permutations(range(h)))
        return pp,np.array([d[:,p]@pw for p in pp],np.int16)
    root = (np.array([0],np.int16),np.array([0],np.int16))
    def append(st,col,a,add):
        s,l = st
        ss,ll = [s],[l]
        for j in range(1,a+1):
            ss.append(add[ss[-1],col])
            ll.append(l+j)
        return np.concatenate(ss),np.concatenate(ll)
    def children(level,a,h,pc,maps):
        _,d,w,add = tables(h)
        ok = np.all(d<=pc,axis=1)
        cols = np.flatnonzero(w%3==2)
        nxt,seen = {},set()
        for old,(s,l) in level.items():
            cand = cols
            for j in range(1,a+1):
                v = add[s[:,None],cand if j==1 else add[cand,cand]]
                lens = w[v]+l[:,None]+j
                cand = cand[~np.any(ok[v]&((lens==3)|(lens==6)|(lens==12)),axis=0)]
            for col in cand.tolist():
                t = tuple(sorted((*old,col)))
                if t not in seen:
                    seen.update(map(tuple,np.sort(maps[:,t],axis=1).tolist()))
                    nxt[t] = append((s,l),col,a,add)
        return nxt
    records = []
    for hr in (5,6):
        base = {():root}
        for b in range(hr,10):
            for nb,o,z in profiles:
                if b!=nb:
                    continue
                for H in base:
                    for grow in range(1+int(hr==5 and o>0)):
                        h = hr+grow
                        pc = (2,)*hr+(1,)*grow
                        pp,maps = sym(h)
                        stab = [i for i,p in enumerate(pp)
                                if (not grow or p[-1]==h-1)
                                and tuple(sorted(int(maps[i,v]) for v in H))==H]
                        st = root
                        for v in H:
                            st = append(st,v,2,tables(h)[3])
                        light = {():st}
                        for _ in range(o-grow):
                            light = children(light,1,h,pc,maps[stab])
                            if not light:
                                break
                        records.extend([list(pc),list(H),list(L),z] for L in light)
            if b<9:
                base = children(base,2,hr,(2,)*hr,sym(hr)[1])
                if not base:
                    break
    return records

path = Path("egz76_marked_survivors.json")
records = json.loads(path.read_text()) if path.is_file() else rebuild()
assert len(records)==39 and all(len(rec[0])==6 for rec in records)
path.write_text(json.dumps(records))
pw,d,w,add = tables(6)
shift = np.flatnonzero(w%3==0)
opposite = ((-d[shift])%3)@pw
assert len(shift)==243
target = np.isin(np.arange(100),[9,18,36,45,63,72])

class Screen:
    def __init__(self,rec):
        pc,H,L,z = rec
        self.mx = 3*np.array(pc+[2]*len(H)+[1]*len(L))+2
        n = len(H)+len(L)
        self.D = d[H+L].T.copy()
        self.D[-1] += (-1-self.D.sum(axis=0))%9
        self.U = np.array(list(product(range(3),repeat=n)),np.int16)
        self.R = (self.U@self.D.T)%3
        self.res = np.column_stack((self.R,self.U))
        self.ts = 3*np.array(list(product(*(range(1+m//3) for m in self.mx[6:]))),np.int16)
        self.tsum = self.ts.sum(axis=1)
        self.tD = self.ts@self.D.T
        p = 3**np.arange(n-1,-1,-1)
        self.neg = (-self.U%3)@p
        self.rep = np.flatnonzero(np.arange(len(self.U)) < self.neg)
        self.cache = {}

    def group(self,i):
        if i not in self.cache:
            u = self.U[i]
            x = (self.tD+u@self.D.T)%9
            assert np.all(x%3==self.R[i])
            self.cache[i] = (u+self.ts, self.tsum+u.sum(), (x//3)@pw)
        return self.cache[i]

    def test(self,c):
        mass = np.prod((c-self.res)//3+1,axis=1)
        order = self.rep[np.argsort(-(mass[self.rep]+mass[self.neg[self.rep]]),kind="stable")]
        best = 0
        for num,i in enumerate(order,1):
            left = np.arange(243)
            for k,ops in ((i,shift),(self.neg[i],opposite)):
                if mass[k]==0:
                    continue
                r = self.R[k]
                y,l,carry = self.group(k)
                use = np.all(y<=c[6:],axis=1)
                ok = np.all(r+3*d<=c[:6],axis=1)
                idx = add[carry[use,None],ops[left]]
                lengths = l[use,None]+r.sum()+3*w[idx]
                left = left[~np.any(ok[idx]&target[lengths],axis=0)]
                if not len(left):
                    return num,243
            best = max(best,243-len(left))
        return 0,best

stats,by_profile = Counter(),Counter()
pending = []
maxdir = 0
for i,rec in enumerate(records):
    sc = Screen(rec)
    mx,z = sc.mx,rec[3]
    top = np.r_[mx,np.full(z,2,dtype=int)]
    assert len(top)==12 and sum(top)==78
    common = sc.test(mx-2)
    single = (0,0) if common[0] else sc.test(mx-1)
    maxdir = max(maxdir,common[0],single[0])
    hits = Counter()
    for a,b in combinations_with_replacement(range(12),2):
        c = top.copy()
        c[a] -= 1
        c[b] -= 1
        anchors = np.flatnonzero(c==0).tolist() if min(c)==0 else list(range(12))
        if common[0]:
            stage = "common"
        elif a!=b and single[0]:
            stage = "single"
        else:
            result = sc.test(c[:len(mx)])
            maxdir = max(maxdir,result[0])
            stage = "individual" if result[0] else "pending"
            if not result[0]:
                pending.append([i,a,b,anchors,result[1]])
        stats[stage,"caps"] += 1
        stats[stage,"anchors"] += len(anchors)
        by_profile[z,stage] += 1
        hits[stage] += 1
    print(i,"cap-zero columns",z,"common",common,"one-unit",single,dict(hits),flush=True)
Path("egz76_pending.json").write_text(json.dumps(pending))
print("exact marked cases",dict(stats),"by profile",dict(by_profile))
print("largest successful direction index",maxdir,"pending",len(pending),pending[:12])
```
