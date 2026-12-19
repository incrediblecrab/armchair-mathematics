```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

# Cover unbounded sets of degree-one generators by closed-cone subtraction.
# At Horn depth D each arm has width >= 2D (the two Weyl inequalities
# bounding nu_i-mu_i). Thus an arm with p<2D positive gaps has a gap >=2,
# although its position need not be known. Try a four-hive witness for
# EVERY possible position. The witness need not itself be strict.
def little(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    ix={p:k for k,p in enumerate(cells)}
    top=[ix.get((i-1,j),-1) for i,j in cells]
    right=[ix.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; w[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
        return ans
    return dfs(0,2)

horn=[]
for r in range(1,8):
    items=[]; by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p); items.append(item); by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if little(a,b,v)==1:
                    h=int(f"{k:08b}"[::-1],2)
                    horn.append((i,j,h,r))
                    if i!=j: horn.append((j,i,h,r))
assert len(set(horn))==len(horn)==8499
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,8>;
struct Arm{P p;int weight;vector<int16_t> score[3];};
int lr(P a,P b,P v){
    int row[64],top[64],right[64],w[64],used[8]{},start[8],len=0;
    for(int i=0;i<8;i++){
        if(v[i]<a[i])return 0;
        start[i]=len;
        for(int j=v[i]-1;j>=a[i];j--){
            row[len]=i;right[len]=(j<v[i]-1)?len-1:-1;top[len]=-1;
            if(i&&j>=a[i-1]&&j<v[i-1])top[len]=start[i-1]+v[i-1]-1-j;
            len++;
        }
    }
    assert(len==accumulate(b.begin(),b.end(),0));
    auto dfs=[&](auto&&self,int k,int lim)->int{
        if(k==len)return 1;
        int ans=0,lo=top[k]<0?0:w[top[k]]+1,hi=right[k]<0?row[k]:min(row[k],w[right[k]]);
        for(int z=lo;z<=hi;z++){
            if(used[z]>=b[z]||(z&&used[z]>=used[z-1]))continue;
            used[z]++;w[k]=z;ans+=self(self,k+1,lim-ans);used[z]--;
            if(ans==lim)break;
        }
        return ans;
    };
    return dfs(dfs,0,4);
}
int main(){
    vector<array<int,4>> H(8499);for(auto&h:H)for(auto&x:h)cin>>x;
    vector<Arm>A(1024);
    for(int code=0;code<1024;code++){
        int m=code%128,d=code/128-1;
        if(d>=0&&!(m>>d&1))continue;
        auto& a=A[code];int s=0;
        for(int j=6;j>=0;j--){s+=((m>>j)&1)+(d==j);a.p[j]=s;}
        a.weight=accumulate(a.p.begin(),a.p.end(),0);
        int ss[256]{};
        for(int k=1;k<256;k++)ss[k]=ss[k&(k-1)]+a.p[__builtin_ctz(k)];
        for(int f=0;f<3;f++)for(auto h:H)a.score[f].push_back(8*ss[h[f]]-h[3]*a.weight);
    }
    for(int layer=0;layer<=7;layer++){
        // Each stored byte is zero for no witness; otherwise it is the
        // exact maximum proper Horn slack of this four-hive boundary.
        // Encode max slack zero as one: we only query positive depths.
        vector<unsigned char> cost(1<<21,255);
        long long found=0;
        for(int i=0;i<128;i++){
            int ia=i+128*layer;
            if(A[ia].score[0].empty())continue;
            for(int j=layer?0:i;j<128;j++)for(int k=j;k<128;k++){
                array<int,3> ids{ia,j,k};
                int w=A[ia].weight+A[j].weight+A[k].weight;
                if(w%8)continue;
                int q=w/8;
                sort(ids.begin(),ids.end(),[&](int u,int v){return A[u].weight<A[v].weight;});
                if(A[ids[0]].p[0]<=1)continue; // Pieri
                P v;for(int z=0;z<8;z++)v[z]=q-A[ids[2]].p[7-z];
                if(lr(A[ids[1]].p,A[ids[0]].p,v)<4)continue;
                auto p=A[ia].score[0].data(),b=A[j].score[1].data(),c=A[k].score[2].data();
                int maxs=0,mins=0;
                for(int r=0;r<8499;r++){
                    int val=p[r]+b[r]+c[r];maxs=max(maxs,val);mins=min(mins,val);
                }
                assert(mins==0&&maxs%8==0);int val=max(1,maxs/8);
                if(layer){
                    cost[(i<<14)|(j<<7)|k]=val;cost[(i<<14)|(k<<7)|j]=val;
                }else{
                    array<int,3> o{i,j,k};
                    do{cost[(o[0]<<14)|(o[1]<<7)|o[2]]=val;}while(next_permutation(o.begin(),o.end()));
                }
                found++;
            }
        }
        ofstream raw("raw"+to_string(layer),ios::binary);
        raw.write((char*)cost.data(),cost.size());raw.close();
        // Boolean-lattice subset minimum: permits vanishing gaps of h.
        for(int j=0;j<21;j++)for(int s=0;s<(1<<21);s+=2<<j)
            for(int k=s;k<s+(1<<j);k++)cost[k+(1<<j)]=min(cost[k+(1<<j)],cost[k]);
        ofstream out("zeta"+to_string(layer),ios::binary);out.write((char*)cost.data(),cost.size());
        cout<<"repeat position (0=none) "<<layer<<" certified shapes up to unmarked permutations "<<found<<endl;
    }
}
'''
def loss(m):
    cuts=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
L=list(map(loss,range(128))); R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
assert len(reps)==7885
with TemporaryDirectory(prefix="s9_depth_") as name:
    wd=Path(name); (wd/"depth.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","depth.cpp","-o","depth"],cwd=wd,check=True)
    subprocess.run(["./depth"],cwd=wd,check=True,timeout=210,
                   input="".join("%d %d %d %d\n"%h for h in sorted(horn)).encode())
    raw=[np.fromfile(wd/f"raw{i}",dtype=np.uint8).reshape((128,)*3) for i in range(8)]
    Z=[np.fromfile(wd/f"zeta{i}",dtype=np.uint8).reshape((128,)*3) for i in range(8)]
    bare=Counter(); improved=Counter(); worst=[]; digest=sha256()
    def sub(m):
        k=m
        while True:
            yield k
            if not k: break
            k=(k-1)&m
    def witness(t,j,D):
        for a in sub(t[0]):
            for b in sub(t[1]):
                for c in sub(t[2]):
                    if raw[j][a,b,c]<=D:return a,b,c
        raise AssertionError
    maxfinite=0; example=None
    for t in reps:
        initial=int(Z[0][t]); best=initial; bestf=None
        for f in range(3):
            u=(t[f],t[(f+1)%3],t[(f+2)%3]); m=u[0]
            vals=[int(Z[j+1][u]) for j in range(7) if m>>j&1]
            if not vals:continue
            depth=max(m.bit_count()//2+1,max(vals))
            if depth<best:best=depth;bestf=(f,u)
        bare[initial]+=1;improved[best]+=1
        digest.update(("%d,%d,%d:%d\n"%(*t,best)).encode())
        if best==255:worst.append(t)
        elif best>maxfinite or (best==maxfinite and bestf and not example[2]):
            maxfinite=best
            if bestf:
                f,u=bestf
                cert=[(j+1,witness(u,j+1,best)) for j in range(7) if u[0]>>j&1]
            else:cert=[(0,witness(t,0,best))]
            example=(t,best,bestf,cert)
    print("Depth thresholds over all 7885 supports (255=no certificate); binary",sorted(bare.items()),
          "with one compulsory repeat",sorted(improved.items()))
    print("Worst finite certificate (support, D, marked arm and rotation, repeat-position/witness masks)",
          example)
    print("Unresolved even at arbitrary depth",len(worst),worst[:50])
    print("Depth table SHA256",digest.hexdigest(),"raw LR/Horn tables SHA256",
          sha256(b"".join(x.tobytes() for x in raw)).hexdigest())
```
