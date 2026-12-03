```python
from pathlib import Path
import tempfile, time, sys

out = Path(tempfile.mkdtemp(prefix="closure17-", dir=".")).resolve()
print("generator and certificates:", out, flush=True)
source = r'''
from math import comb
from pathlib import Path
import time, json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

d = 17
N = 1 << d
full = N-1
S = np.arange(N, dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(N)), np.int8, N)
rev = np.zeros(N, np.int32)
for i in range(d):
    rev |= ((S >> i) & 1) << (d-1-i)
rc = rev ^ full
pref = np.array([pc[S & ((1 << j)-1)] for j in range(d+1)])
peak = (2*pref-np.arange(d+1,dtype=np.int8)[:,None]).max(axis=0)
add = [S]
strip = [S]
for h in range(17):
    z = full ^ add[-1]
    add.append(add[-1] | (z & -z))       # fill earliest h+1 missing bits
    strip.append(strip[-1] & (strip[-1]-1))

def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def K(m,t):
    h,e = divmod(m-t,2)
    return (1 << e)*L(t+2*h,h)

# Zeta transform of prefix dominance. Write a mask as a strict partition
# with parts d-i for its occupied zero-based positions i. Dominance of
# prefix counts is diagram containment. Insert cells row first and within
# each row in increasing column order: each contained diagram contributes
# exactly once.
moves = []
for row in range(d):
    for i in range(d-1,row-1,-1):
        m = ((S >> i)&1).astype(bool) & (pref[i] == row)
        if i+1 < d:
            m &= ((S >> (i+1))&1) == 0
        x = S[m]
        y = x ^ ((1<<i) | ((1<<(i+1)) if i+1<d else 0))
        moves.append((x,y))
def zeta(v):
    u = v.copy()
    for x,y in moves:
        u[:,x] += u[:,y]
    return u

# Independent spot checks of the transform, including masks of varying rank.
rng = np.random.default_rng(413)
u0 = np.zeros((1,N),np.int64)
uu = rng.choice(N,500,replace=False)
u0[0,uu] = rng.integers(1,20,len(uu))
zu = zeta(u0)
for x in rng.choice(N,150,replace=False):
    assert zu[0,x] == u0[0,uu[np.all(pref[:,uu] <= pref[:,x,None],axis=0)]].sum()

class Engine:
    def __init__(self,p,q,r):
        self.p,self.q,self.r = p,q,r
        n = p+q+d
        self.splits = [K(m,p)*K(n-m,q) for m in range(p,n-q+1)]
        self.B = max(self.splits)
        aa,ss,bb = [],[],[]
        for a in range(min(p,8)+1):
            for b in range(min(q,8-a)+1):
                e = S[peak >= np.maximum(2*a,2*pc+2*b-d)]
                aa.append(np.full(len(e),a,np.int8))
                ss.append(e)
                bb.append(np.full(len(e),b,np.int8))
        self.a,self.s,self.b = map(np.concatenate,(aa,ss,bb))
        a,s,b = self.a,self.s,self.b
        self.P = ((pref[2*r,s] >= a+r) &
                  (pc[s]-pref[2*r+1,s]+b <= 8-r))
        self.w = (np.array([comb(p,i) for i in range(min(p,8)+1)],np.int64)[a] *
                  np.array([comb(q,i) for i in range(min(q,8)+1)],np.int64)[b])
        assert int(self.w[self.P].sum()) == self.B
        self.orient = [(a,s),(b,rc[s])]
        self.codes = (a.astype(np.int32)*9+b)*N+s
        self.mirror = (b.astype(np.int32)*9+a)*N+rc[s]
        self.time0 = time.monotonic()

    def mass(self,which,side):
        a,s = self.orient[side]
        v = np.zeros((int(a.max())+1,N),np.int64)
        np.add.at(v,(a[which],s[which]),self.w[which])
        return zeta(v)

    def sector_mass(self,Z,c,T):
        # Weight of types with f_S(j)-a <= f_T(j)+c at EVERY prefix.
        ans = np.zeros_like(T,dtype=np.int64)
        for a,row in enumerate(Z):
            if a+c >= 0:
                ans += row[add[a+c][T]]
        return ans

    def sector(self,side,c,T):
        a,s = self.orient[side]
        ans = np.ones(len(s),dtype=bool)
        for j in range(d+1):
            ans &= pref[j,s]-a <= int(pref[j,T])+c
        return ans

    def solve(self,allow,out,label,symmetric=False):
        a,s,b,w,P = self.a,self.s,self.b,self.w,self.P
        if symmetric:
            assert self.p == self.q and self.r == 4
            idx = np.searchsorted(self.codes[np.argsort(self.codes)],self.mirror)
            assert np.array_equal(allow,allow[np.argsort(self.codes)[idx]])
            keep = allow & (self.codes <= self.mirror)
            mult = 1+(self.codes != self.mirror).astype(np.int64)
        else:
            keep = allow
            mult = np.ones(len(w),np.int64)
        W = w*mult
        I,J = np.flatnonzero(keep & ~P),np.flatnonzero(keep & P)
        assert W[J].sum() == w[allow & P].sum()
        assert W[I].sum() == w[allow & ~P].sum()
        total = int(W[I].sum())
        base = int(W[J].sum())
        INF = max(total,base)+1
        assert 4*INF < 2**31
        nnode = 2
        us,vs,ws = [],[],[]
        def edges(u,v,cap):
            u,v = np.broadcast_arrays(np.asarray(u,dtype=np.int32),
                                      np.asarray(v,dtype=np.int32))
            us.append(u.ravel()); vs.append(v.ravel())
            ws.append(np.broadcast_to(np.asarray(cap,dtype=np.int64),u.shape).ravel())

        # Against a product vertex (A,T,B), intersection fails iff
        # f_T(j)-A <= f_complement(S)(j)+a-1 for every j.
        # If a=0 this requires A>=1 and compares strip_{A-1}(T) with
        # complement(S). If a>=1 it compares strip_A(T) with
        # add_{a-1}(complement(S)). The other constraint is exactly the
        # same test after reversing and complementing the middle trace.
        starts = []
        targets = []
        maps = {}
        for side,(A,T) in enumerate(self.orient):
            h = self.r if side == 0 else 8-self.r
            tail = full ^ ((1 << (2*h+1))-1)
            ent = np.full(len(I),-1,np.int32)
            Aout,Tout = A[I],T[I]
            for flag in (0,1):
                key = (0 if symmetric else side,flag)
                if key not in maps:
                    good = (pref[2*h] >= h+flag) & (pc[S & tail] <= 8-h)
                    xs = S[good]
                    ids = np.full(N,-1,np.int32)
                    ids[xs] = np.arange(nnode,nnode+len(xs),dtype=np.int32)
                    nnode += len(xs)
                    maps[key] = ids
                    # Reachability x -> y is exactly prefix(y)<=prefix(x)
                    # inside this domain. Drop extra rightmost bits first;
                    # then shift matched bits to their destinations from
                    # right to left, never exceeding the final tail count.
                    for i in range(d-1):
                        z = xs[((xs >> i)&3)==1]
                        y = z ^ (3<<i)
                        ok = ids[y]>=0
                        edges(ids[z[ok]],ids[y[ok]],INF)
                    for i in range(d):
                        z = xs[(xs >> i)==1]
                        y = z ^ (1<<i)
                        ok = ids[y]>=0
                        edges(ids[z[ok]],ids[y[ok]],INF)
                ids = maps[key]
                for aval in np.unique(Aout):
                    if int(aval==0) != flag:
                        continue
                    ix = np.flatnonzero(Aout==aval)
                    upper = add[max(0,int(aval)-1)][full ^ Tout[ix]]
                    # Any target has at most 8-h ones in its tail. Since
                    # it must also pass the boundary-prefix test, later
                    # ones of the upper mask beyond that budget are redundant.
                    upper = upper ^ strip[8-h][upper & tail]
                    ent[ix] = ids[upper]
                valid = np.flatnonzero(A[J]>=flag)
                tgt = np.empty(len(valid),np.int32)
                for aval in np.unique(A[J[valid]]):
                    ix = np.flatnonzero(A[J[valid]]==aval)
                    tgt[ix] = ids[strip[int(aval)-flag][T[J[valid[ix]]]]]
                assert (tgt>=0).all()
                targets.append((valid,tgt))
            starts.append(ent)

        prodids = np.arange(nnode,nnode+len(J),dtype=np.int32)
        nnode += len(J)
        edges(prodids,1,W[J])
        for ix,tgt in targets:
            edges(tgt,prodids[ix],INF)

        # Collapse all outsiders with identical obligations, without
        # discarding any weight. Single obligations become source arcs.
        x,y = np.minimum(*starts),np.maximum(*starts)
        single = ((x<0)|(x==y)) & (y>=0)
        if single.any():
            uniq,inv = np.unique(y[single],return_inverse=True)
            sw = np.zeros(len(uniq),np.int64)
            np.add.at(sw,inv,W[I[single]])
            edges(0,uniq,sw)
        double = (x>=0)&(x!=y)
        if double.any():
            stride = nnode
            pairs,inv = np.unique(x[double].astype(np.int64)*stride+y[double],
                                  return_inverse=True)
            dw = np.zeros(len(pairs),np.int64)
            np.add.at(dw,inv,W[I[double]])
            oi = np.arange(nnode,nnode+len(pairs),dtype=np.int32)
            nnode += len(pairs)
            edges(0,oi,dw)
            edges(oi,pairs//stride,INF)
            edges(oi,pairs%stride,INF)
        G = csr_matrix((np.concatenate(ws),(np.concatenate(us),np.concatenate(vs))),
                       shape=(nnode,nnode))
        del us,vs,ws
        print(label,"nodes, arcs, available product weight, outside weight:",
              nnode,G.nnz,base,total,flush=True)
        ff = maximum_flow(G,0,1,method="dinic")
        F = ff.flow.tocsr()
        val = int(ff.flow_value)
        R = G-F
        R.eliminate_zeros()
        reach = np.zeros(nnode,bool)
        reach[breadth_first_order(R,0,return_predecessors=False)] = True
        assert not reach[1]
        cut = int(G[reach][:,~reach].sum())
        assert cut == val
        del R
        # Save an actual feasible flow and cut, not just their common value.
        fco = F.tocoo()
        ix = fco.data>0
        fu,fv,fw = fco.row[ix],fco.col[ix],fco.data[ix].astype(np.int64)
        assert (fw <= np.asarray(G[fu,fv]).ravel()).all()
        net = np.zeros(nnode,np.int64)
        np.add.at(net,fu,fw); np.add.at(net,fv,-fw)
        assert net[0] == val and net[1] == -val and not net[2:].any()
        np.savez_compressed(out/(label+"-flow.npz"),u=fu,v=fv,w=fw,
                            src_side=np.packbits(reach),allowed=np.packbits(allow),
                            nodes=nnode,flow=val,base=base,total=total,symmetric=symmetric)
        del F,fco,G,ff
        got = np.ones(len(I),bool)
        for e in starts:
            good = e>=0
            got[good] &= reach[e[good]]
        chosen = np.zeros(len(s),bool)
        chosen[I[got]] = True
        if symmetric:
            sort = np.argsort(self.codes)
            sel = np.flatnonzero(chosen)
            chosen[sort[np.searchsorted(self.codes[sort],self.mirror[sel])]] = True
        # Recompute D(O) from the prefix formula independently of graph
        # construction: a conflict at a vertex is a dominance down-set
        # rooted at its complementary mask and its omission count minus 1.
        deleted = np.zeros(len(s),bool)
        for side,(A,T) in enumerate(self.orient):
            Z = self.mass(chosen,side)
            for av in np.unique(A[allow&P]):
                ix = np.flatnonzero(allow & P & (A==av))
                deleted[ix] |= self.sector_mass(Z,int(av)-1,full^T[ix]) > 0
        fam = chosen | (allow & P & ~deleted)
        bound = int(w[fam].sum())
        assert bound == base+total-val
        print(label,"maxflow=cut",val,"added",int(w[chosen].sum()),
              "paid",int(w[deleted].sum()),"relaxed bound",bound,
              "global gain upper bound",bound-self.B,flush=True)
        return bound,fam

    def split(self,fam,allow):
        # A virtual prefix path U=(c,T) and its dual (-1-c,complement T)
        # cannot both be occupied from below: at each prefix the sum is
        # <=j-1. Excluding either whole sector therefore covers every
        # genuine clique, and in particular excludes an incompatible pair
        # of optimizer vertices whenever both masses are positive.
        best = None
        for side in range(2):
            Z = self.mass(fam,side)
            for c in range(-Z.shape[0]+1,1):
                l = self.sector_mass(Z,c,S)
                r = self.sector_mass(Z,-1-c,full^S)
                v = np.minimum(l,r)
                i = int(v.argmax())
                cand = (int(v[i]),int(l[i]+r[i]),side,c,i,int(l[i]),int(r[i]))
                if best is None or cand>best:
                    best = cand
        m,_,side,c,i,l,r = best
        if not m:
            return None
        x = self.sector(side,c,i)
        y = self.sector(side,-1-c,full^i)
        assert not (x & y).any()
        assert int(self.w[x & fam].sum())==l and int(self.w[y & fam].sum())==r
        print("incompatible sector branch (side,c,mask), optimizer weights:",
              (side,c,i),(l,r),flush=True)
        return (side,c,i),(allow & ~x,allow & ~y)
'''
(out/"closure.py").write_text(source)
sys.path.insert(0,str(out))
from closure import Engine, np, json
t = time.monotonic()
E = Engine(4,4,4)
allow = np.ones(len(E.s),bool)
B0,fam = E.solve(allow,out,"root",symmetric=True)
assert B0 >= E.B
if B0 > E.B:
    result = E.split(fam,allow)
    if result is None:
        # Count bad pairs directly from the paper's definitions via
        # subset-intersection histograms if an apparent winner is returned.
        from closure import pc, full
        ix = np.flatnonzero(fam)
        ok = True
        for h,i in enumerate(ix):
            jj = ix[h:]
            ni = (np.maximum(0,4-E.a[i]-E.a[jj]) + pc[E.s[i]&E.s[jj]]
                  + np.maximum(0,E.b[i]+E.b[jj]-4))
            nz = (np.maximum(0,E.a[i]+E.a[jj]-4) + pc[full^(E.s[i]|E.s[jj])]
                  + np.maximum(0,4-E.b[i]-E.b[jj]))
            assert (ni>=4).all() and (nz>=4).all()
        assert int(E.w[ix].sum()) > max(E.splits)
        np.savez_compressed(out/"verified-witness.npz",a=E.a[ix],s=E.s[ix],b=E.b[ix])
        print("VERIFIED WIN",B0,"split counts",E.splits,"types",len(ix),flush=True)
    else:
        rule,children = result
        print("branch rule saved; elapsed seconds",round(time.monotonic()-t,2),flush=True)
        with open(out/"root-branch.json","w") as f:
            json.dump(dict(rule=rule,benchmark=E.B,root_bound=B0),f)
        for j,ch in enumerate(children):
            if time.monotonic()-t > 130:
                print("deferred child",j,flush=True)
                break
            ub,cf = E.solve(ch,out,"child"+str(j))
            if ub>E.B:
                E.split(cf,ch)
else:
    print("priority unrestricted maximum",E.B,flush=True)
```
