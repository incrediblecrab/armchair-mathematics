```python
# Reduce Z/6 masks to a four-layer Z/2 graph by majority on each parity
# class. Unlike the size-profile relaxation, a successful reduction gives
# a certificate regardless of how the six cross pairs fit together.
import itertools as it
import math
import pathlib
import shutil
import subprocess
import tempfile
from collections import Counter

import numpy as np

def neg(a, n):
    return sum(1 << (-g % n) for g in range(n) if a >> g & 1)

def sumset(a, b, n):
    return sum(1 << g for g in range(n) if any(
        (a >> k & 1) and (b >> ((g-k) % n) & 1) for k in range(n)))

def oriented_pairs(n):
    return [(a,b) for a,b in it.product(range(1 << n), repeat=2)
            if not a & neg(b,n)]

# First certify every possible quotient. For each actual Q find a nonzero
# integer left certificate y>=0, y^T Q<=0. No three-layer exclusion, arc
# reversal assumption, or floating point solver is used here.
def quotient_census():
    edges = np.array(oriented_pairs(2), dtype=np.int16)
    sm = np.array([[sumset(a,b,2) for b in range(4)] for a in range(4)])
    pc = np.array([a.bit_count() for a in range(4)])
    ep = list(it.combinations(range(4),2))
    bounds = Counter()
    vectors = sorted((max(y),y) for y in it.product(range(5),repeat=4)
                     if math.gcd(*y)==1)
    def det3(a,b,c):
        return (a[:,0]*(b[:,1]*c[:,2]-b[:,2]*c[:,1])
                - a[:,1]*(b[:,0]*c[:,2]-b[:,2]*c[:,0])
                + a[:,2]*(b[:,0]*c[:,1]-b[:,1]*c[:,0]))
    for prefix in range(9):
        A = np.zeros((9**5,4,4),dtype=np.int16)
        digits = np.arange(9**5)
        for k,(i,j) in enumerate(ep):
            digit = np.full(len(A),prefix) if k==0 else digits//(9**(k-1))%9
            A[:,i,j],A[:,j,i] = edges[digit].T
        T = A.copy()
        for k in range(4):
            T |= sm[A[:,:,k,None],A[:,None,k,:]].astype(T.dtype)
        Q = 2*pc[A]-pc[T]
        todo = np.arange(len(Q))
        for norm,y in vectors:
            if not len(todo):
                break
            ok = np.all(np.einsum("i,bij->bj",y,Q[todo])<=0,axis=1)
            bounds[norm] += int(ok.sum())
            todo = todo[~ok]
        # If necessary, enumerate extreme rays of {y>=0, -Q^T y>=0}
        # by triples of active planes. All reported certificates are
        # checked directly, so exhaustiveness of this fallback is not
        # needed for an exclusion.
        for inds in it.combinations(range(8),3):
            if not len(todo):
                break
            C = np.concatenate((np.broadcast_to(np.eye(4,dtype=np.int64),
                                                (len(todo),4,4)),
                                -Q[todo].transpose(0,2,1)),axis=1)
            m = C[:,inds,:]
            v = np.stack([(-1)**k*det3(*m[:,:,[j for j in range(4) if j!=k]].transpose(1,0,2))
                          for k in range(4)],axis=1)
            v *= np.sign(v.sum(axis=1))[:,None]
            ok = ((v>0).any(axis=1) & (v>=0).all(axis=1) &
                  (np.einsum("bi,bij->bj",v,Q[todo])<=0).all(axis=1))
            bounds["cofactor"] += int(ok.sum())
            todo = todo[~ok]
        if len(todo):
            raise AssertionError(("uncertified quotient",A[todo[0]].tolist(),Q[todo[0]].tolist()))
    assert sum(bounds.values())==9**6
    print("Z/2 independent four-layer quotients certified:",sum(bounds.values()),
          "by certificate infinity norm (up to 4), then fallback:",dict(bounds),flush=True)

quotient_census()

# Let J_ij be the parity classes containing >=2 offsets of A_ij. J is
# oriented: opposite directions cannot both occupy >=2 of the same three
# positions (after negating one direction). J_ii is empty, since the even
# internal offsets allowed are at most one of +/-2, and the odd internal
# offsets at most one of +/-1. Let L be the parities reached through two
# quotient arcs. For each parity in L the ORIGINAL graph reaches ALL THREE
# offsets: two 2-subsets of Z/3 sum to Z/3. On the diagonal 0 cannot be in L.
#
# With R0=A_ij union (A_ij+(D_i union D_j)), the true gap is at most
#   2|A_ij| - |R0 union lift(L)|.
# The quotient gap is exactly 2|J_ij|-|J_ij union L|. Test domination of
# the first by k_i times the second for every possible L, even unrealizable
# ones. One positive scale per ROW suffices: Qx>0 would imply Qquot*x>0.
pc = int.bit_count
ds = [d for d in range(64) if not d & neg(d,6)]
sm = [[sumset(a,b,6) for b in range(64)] for a in range(64)]
edges = oriented_pairs(6)
ori = np.zeros((64,64),dtype=np.int64)
for a,b in edges:
    ori[a,b]=1
lift = [0,21,42,63]
maj = [(pc(a&21)>=2)+2*(pc(a&42)>=2) for a in range(64)]
assert all(maj[d]==0 for d in ds)

# Since |Qquot_ij|<=2 and the numerator is an integer in [-6,6],
# every nonempty positive scale interval has a representative in
# {1/2,1,3/2,...,6}. Store these 12 possibilities as bits.
def scales(a,r,diag):
    mask = (1<<12)-1
    j = maj[a]
    for L in ([0,2] if diag else range(4)):
        old = 2*pc(a)-pc(r|lift[L])
        new = 2*pc(j)-pc(j|L)
        mask &= sum(1<<(t-1) for t in range(1,13) if 2*old<=t*new)
    return mask

local = np.array([[[scales(a,a|sm[a][d|e],False) for a in range(64)]
                   for e in ds] for d in ds],dtype=np.int32)
selfok = [scales(d,d|sm[d][d],True) for d in ds]
assert all(m&2 for m in selfok)  # all diagonals admit scale 1

# In particular, if at least one endpoint has an even internal arc, and
# neither parity of the direct mask is full, this ordered pair admits k=1.
# Indeed a 1-set expands to >=2 and a 2-set to 3 in each parity class.
nofull = [a for a in range(64) if pc(a&21)<3 and pc(a&42)<3]
for i,d in enumerate(ds):
    for j,e in enumerate(ds):
        if (d|e)&21:
            assert all(local[i,j,a]&2 for a in nofull)
assert sum(a in nofull and b in nofull for a,b in edges)==625

# Exact count of named assignments admitting the rowwise certificate.
# For one row, feasible scales form an interval. Its nonemptiness indicator
# is the number of feasible grid points MINUS the number of adjacent pairs
# of feasible grid points. Multiply this identity for the four rows.
events = [(1<<i,1) for i in range(12)] + [(3<<i,-1) for i in range(11)]
states = [(i,m,s) for i in range(len(ds)) for m,s in events if selfok[i]&m==m]
N = np.zeros((len(states),len(states)),dtype=np.int64)
for i in range(len(ds)):
    for j in range(len(ds)):
        u = [a for a,(h,_,_) in enumerate(states) if h==i]
        v = [a for a,(h,_,_) in enumerate(states) if h==j]
        left = np.stack([(local[i,j]&states[a][1])==states[a][1] for a in u])
        right = np.stack([(local[j,i]&states[a][1])==states[a][1] for a in v])
        N[np.ix_(u,v)] = left.astype(np.int64)@ori@right.T
assert np.array_equal(N,N.T)

# Sum over multisets of four (diagonal,event) states, restoring their
# labeling multiplicities. 128-bit accumulation; no numerical LP pruning.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z=__int128_t;
string dec(Z x){
    assert(x>=0); if(!x)return "0";string s;
    while(x){s+=char('0'+int(x%10));x/=10;}reverse(s.begin(),s.end());return s;
}
int main(){
    int n;cin>>n;
    vector<int> sign(n),even(n),sat(n),one(n);
    for(int i=0;i<n;i++)cin>>sign[i]>>even[i]>>sat[i]>>one[i];
    vector<vector<int>> p(n,vector<int>(n));
    for(auto &r:p)for(auto &a:r)cin>>a;
    Z E[5]={},S[5]={},all=0,unit=0;
    for(int a=0;a<n;a++)for(int b=a;b<n;b++)if(p[a][b])
    for(int c=b;c<n;c++)if(p[a][c]&&p[b][c]){
        long long abc=1LL*p[a][b]*p[a][c]*p[b][c];
        for(int d=c;d<n;d++){
            int ab=a==b,bc=b==c,cd=c==d;
            int k=ab&&bc&&cd ? 1 : (ab&&bc)||(bc&&cd) ? 4 :
                  ab&&cd ? 6 : (ab||bc||cd) ? 12 : 24;
            Z w=Z(abc)*p[a][d]*p[b][d]*p[c][d]*k*
                (sign[a]*sign[b]*sign[c]*sign[d]);
            all+=w;
            E[even[a]+even[b]+even[c]+even[d]]+=w;
            S[sat[a]+sat[b]+sat[c]+sat[d]]+=w;
            if(one[a]&&one[b]&&one[c]&&one[d])unit+=w;
        }
    }
    cout<<dec(all)<<" "<<dec(unit)<<"\n";
    for(auto v:E)cout<<dec(v)<<" ";cout<<"\n";
    for(auto v:S)cout<<dec(v)<<" ";cout<<"\n";
}
"""
data = [str(len(states))]
for i,m,s in states:
    data.append(f"{s} {int(bool(ds[i]&21))} {int(pc(ds[i])==2)} {int(m==2)}")
data += [" ".join(map(str,row)) for row in N]
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"parity_count")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    lines = subprocess.check_output([exe],text=True,input="\n".join(data)).splitlines()
covered,unit = map(int,lines[0].split())
ev = list(map(int,lines[1].split()))
sa = list(map(int,lines[2].split()))
allm = 729**6 * 9**4
assert sum(ev)==sum(sa)==covered and unit<=covered<=allm
assert ev[3]+ev[4] >= (6**4+4*3*6**3)*625**6
print("Four Z/6 layers, unrestricted internal and cross masks:")
print("Excluded by common scale 1:",unit)
print("Excluded by local parity-majority tests with independent row scales:",covered,"of",allm)
print("Included in that count, by number of layers with an even internal arc:",ev)
print("Included in that count, by number of saturated internal layers:",sa)
print("Simple subfamily: no full cross parity class, >=3 layers with an even internal arc:",
      (6**4+4*3*6**3)*625**6)
print("Not excluded by this test:",allm-covered,"(not hits)")
```
