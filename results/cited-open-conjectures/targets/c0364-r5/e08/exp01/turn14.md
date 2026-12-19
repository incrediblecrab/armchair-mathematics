```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

# Try full-dimensional generator enumeration, without bounding widths or
# equating any gaps. First determine the actual rays and the exact cost of
# a half-open pulling triangulation in the trace lattice.
def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    pos={p:k for k,p in enumerate(cells)}
    top=[pos.get((i-1,j),-1) for i,j in cells]
    right=[pos.get((i,j+1),-1) for i,j in cells]
    word=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=word[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,word[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; word[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
        return ans
    return dfs(0,2)

horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p);items.append(item);by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    h=int(f"{k:08b}"[::-1],2)
                    horn.append((i,j,h,r))
                    if i!=j: horn.append((j,i,h,r))
H=np.array(sorted(horn),dtype=np.int16).T
assert H.shape==(4,8499) and len(set(horn))==8499
bits=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
C=np.array([8*bits[H[f]&((1<<j)-1)]-H[3]*j
            for f in range(3) for j in range(1,8)],dtype=np.int16)
def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128))); R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
def support(t):return [7*f+j for f,m in enumerate(t) for j in range(7) if m>>j&1]
def minimal(t):
    u=support(t);d=len(u)
    raw=np.unique(C[u].T,axis=0)
    if np.any(np.all(raw==0,axis=1)): return None
    lut=[{int(v):int.from_bytes(np.packbits(raw[:,j]<=v,bitorder="little").tobytes(),"little")
          for v in np.unique(raw[:,j])} for j in range(d)]
    allbits=(1<<len(raw))-1;keep=[]
    for i,row in enumerate(raw.tolist()):
        if min(row)>=0:continue
        dom=allbits^(1<<i)
        for j,v in enumerate(row):
            dom &= lut[j][v]
            if not dom:break
        if not dom:keep.append(i)
    D=np.vstack([np.eye(d,dtype=np.int16),raw[keep]])
    return np.unique(D//np.gcd.reduce(np.abs(D),axis=1)[:,None],axis=0)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=long long;using B=unsigned long long;using V=array<Z,15>;
int main(){
    int d,n;cin>>d>>n;vector<V>A(n);V w{};for(int j=0;j<d;j++)cin>>w[j];
    for(auto&r:A)for(int j=0;j<d;j++)cin>>r[j];
    auto dot=[&](V a,V b){Z s=0;for(int j=0;j<d;j++)s+=a[j]*b[j];return s;};
    vector<V>rs(d);for(int j=0;j<d;j++)rs[j][j]=1;
    vector<int>todo(n),facet; iota(todo.begin(),todo.end(),0);
    for(int j=0;j<d;j++){
        V e{};e[j]=1;auto it=find(A.begin(),A.end(),e);assert(it!=A.end());
        facet.push_back(it-A.begin());
    }
    int peak=d,steps=0;Z pairs=0;auto begin=chrono::steady_clock::now();
    for(;;){
        int nr=rs.size(),pick=-1;Z best=1LL<<60;vector<int>next;
        for(int i:todo){
            int pos=0,neg=0;for(V r:rs){Z v=dot(A[i],r);pos+=v>0;neg+=v<0;}
            if(!neg)continue;next.push_back(i);Z cost=(Z)neg*pos;
            if(cost<best){best=cost;pick=i;}
        }
        if(pick<0)break;
        if(nr>6000||pairs+best>30000000||chrono::duration<double>(chrono::steady_clock::now()-begin).count()>12){
            cout<<"DD budget steps "<<steps<<" rays "<<nr<<" pairs "<<pairs<<endl;return 0;
        }
        pairs+=best;todo.swap(next);
        int nf=facet.size(),nf64=(nf+63)/64,nr64=(nr+63)/64;
        vector<vector<B>>zr(nr,vector<B>(nf64)),fr(nf,vector<B>(nr64));
        for(int f=0;f<nf;f++)for(int j=0;j<nr;j++)if(!dot(A[facet[f]],rs[j])){
            zr[j][f/64]|=1ULL<<(f%64);fr[f][j/64]|=1ULL<<(j%64);
        }
        vector<V>out;vector<int>pos,neg;vector<Z>val(nr);
        for(int j=0;j<nr;j++){
            val[j]=dot(A[pick],rs[j]);if(val[j]>=0)out.push_back(rs[j]);
            if(val[j]>0)pos.push_back(j);else if(val[j]<0)neg.push_back(j);
        }
        vector<B>common(nf64),live(nr64);
        for(int p:pos)for(int q:neg){
            int count=0;for(int k=0;k<nf64;k++){common[k]=zr[p][k]&zr[q][k];count+=__builtin_popcountll(common[k]);}
            if(count<d-2)continue;
            fill(live.begin(),live.end(),~0ULL);
            for(int k=0;k<nf64;k++)for(B s=common[k];s;s&=s-1){
                const auto&f=fr[64*k+__builtin_ctzll(s)];for(int h=0;h<nr64;h++)live[h]&=f[h];
            }
            int ct=0;for(B s:live)ct+=__builtin_popcountll(s);
            if(ct!=2)continue;
            V r{};Z g=0;for(int j=0;j<d;j++){r[j]=val[p]*rs[q][j]-val[q]*rs[p][j];g=gcd(g,r[j]);}
            assert(g>0);for(int j=0;j<d;j++){r[j]/=g;assert(r[j]>=0&&r[j]<10000000);}
            out.push_back(r);
        }
        facet.push_back(pick);rs.swap(out);peak=max(peak,(int)rs.size());steps++;
        if(rs.empty())break;
    }
    sort(rs.begin(),rs.end());assert(unique(rs.begin(),rs.end())==rs.end());
    ofstream out("rays");
    for(V r:rs){
        for(V a:A)assert(dot(a,r)>=0);
        Z factor=8/gcd(8LL,dot(w,r));
        for(int i=0;i<d;i++)out<<factor*r[i]<<" ";out<<"\n";
    }
    cout<<"DD complete dimensions "<<d<<" rows "<<n<<" cuts "<<steps<<" rays "<<rs.size()
        <<" peak "<<peak<<" crossing pairs "<<pairs<<endl;
}
'''
def faces_and_count(A,rs):
    # Every proper face is an intersection of the original closed
    # halfspaces' supporting hyperplanes. At each face take exactly the
    # inclusion-maximal proper intersections not containing its pull vertex.
    # Maximality must be tested BEFORE excluding intersections containing
    # that vertex: subfaces of omitted facets are not new facets.
    from functools import lru_cache
    inc=A.astype(np.int64)@rs.astype(np.int64).T
    assert inc.min()>=0 and np.all(inc.max(axis=1)>0)
    masks={int.from_bytes(np.packbits(row==0,bitorder="little").tobytes(),"little") for row in inc}
    def maximal(ms):
        ans=[]
        for m in sorted(set(ms),key=lambda x:-x.bit_count()):
            if m and not any(m&z==m for z in ans):ans.append(m)
        return ans
    facets=maximal(masks); full=(1<<len(rs))-1; d=rs.shape[1]
    incid=[sum((f>>j)&1 for f in facets) for j in range(len(rs))]
    # A heavily incident pull vertex tends to eliminate many facets.
    order=sorted(range(len(rs)),key=lambda j:(-incid[j],int(rs[j].sum()),tuple(rs[j])))
    @lru_cache(None)
    def rec(m,dim):
        if m.bit_count()==dim:return 1
        v=next(j for j in order if m>>j&1)
        fs=maximal(m&f for f in facets if m&f!=m)
        return sum(rec(f,dim-1) for f in fs if not f>>v&1)
    count=rec(full,d)
    return len(facets),count,rec.cache_info().currsize,order
ts=[(23,83,105),(14,31,122),(8,127,127)]
s12=[t for t in reps if len(support(t))==12]
ts+=s12[::max(1,len(s12)//8)][:8]
with TemporaryDirectory(prefix="s9fullcone_") as name:
    wd=Path(name);(wd/"dd.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","dd.cpp","-o","run"],cwd=wd,check=True)
    for t in dict.fromkeys(ts):
        u=support(t); d=len(u); A=minimal(t)
        if A is None:continue
        w=[1+k%7 for k in u]
        text=f"{d} {len(A)}\n"+" ".join(map(str,w))+"\n"+"\n".join(" ".join(map(str,r)) for r in A)+"\n"
        (wd/"rays").unlink(missing_ok=True)
        res=subprocess.run(["./run"],cwd=wd,input=text.encode(),stdout=subprocess.PIPE,timeout=22,check=True)
        print(t,res.stdout.decode().strip(),flush=True)
        if not (wd/"rays").exists() or not (wd/"rays").stat().st_size:continue
        rs=np.loadtxt(wd/"rays",dtype=np.int64,ndmin=2)
        assert np.all(rs@w%8==0) and np.min(C[u].T.astype(np.int64)@rs.T)>=0
        if np.linalg.matrix_rank(rs.astype(float))<d:
            print("  no full dimensional fan attempted",flush=True);continue
        nf,ns,ncache,order=faces_and_count(A,rs)
        print("  exact facets",nf,"pulling simplices",ns,"distinct recursive faces",ncache,
              "max primitive trace-ray gap",int(rs.max()),"ray SHA256",sha256(rs.astype("<i4").tobytes()).hexdigest(),
              "pull starts at",rs[order[0]].tolist(),flush=True)
```
