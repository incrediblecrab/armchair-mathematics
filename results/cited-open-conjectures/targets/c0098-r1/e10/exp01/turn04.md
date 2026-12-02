```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, json, shutil, subprocess, zlib

p = 37
inv = [0] + [pow(x,-1,p) for x in range(1,p)]
def reps(k):
    seen = set()
    for tail in combinations(range(2,p),k-2):
        A = (0,1)+tail
        if A not in seen:
            yield A
            for a in A:
                for b in A:
                    if a != b:
                        seen.add(tuple(sorted((x-a)*inv[(b-a)%p]%p for x in A)))

src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using M=uint64_t;
const int p=37, sites=37*36;
unsigned char slope[sites][sites];
int iv[p],Y[sites],k,lim,A[6],sel[38],height[p],extra[p];
M base,axis_slopes[sites],single[sites];
unordered_map<M,vector<int>> bymask;
unordered_map<M,int> cost;
vector<int> pool;

void extend(int from,int num,M actual,M U,M B){
    for(int q=from;q<(int)pool.size();q++){
        int id=pool[q],y=Y[id],s=height[y];
        if(s>=k) continue;
        unsigned char on[37]={};
        M C=actual|single[id];
        bool ok=true;
        for(int j=0;j<num;j++){
            int b=slope[id][sel[j]];
            if(b==37) continue;
            M bit=M(1)<<b;
            if(!(B&bit) || 1+(++on[b])+int((axis_slopes[id]>>b)&1)>k){
                ok=false;break;
            }
            C|=bit;
        }
        if(!ok) continue;
        M V=U+(M(1)<<(6*s));
        int d=__builtin_popcountll(C);
        auto it=cost.emplace(V,d);
        if(!it.second && it.first->second>d) it.first->second=d;
        // A source outside this section already sees all k+num+1 sites
        // in distinct directions outside its vector plane.
        if(k+num+1+d>36) continue;
        sel[num]=id;
        ++height[y];
        extend(q+1,num+1,C,V,B);
        --height[y];
    }
}
void masks(int pos,int n,int left,M C){
    if(left){
        for(int j=pos;j<=n-left;j++)
            masks(j+1,n,left-1,C|(M(1)<<extra[j]));
        return;
    }
    pool.clear();
    for(M sub=C;;sub=(sub-1)&C){
        auto it=bymask.find(sub);
        if(it!=bymask.end()) pool.insert(pool.end(),it->second.begin(),it->second.end());
        if(!sub) break;
    }
    extend(0,1,base,1,base|C);
}
int main(){
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)iv[i]=j;
    for(int i=0;i<sites;i++)Y[i]=i/p+1;
    for(int i=0;i<sites;i++)for(int j=0;j<sites;j++)
        slope[i][j]=(Y[i]==Y[j]?37:((j%p-i%p+p)*iv[(Y[i]-Y[j]+p)%p])%p);
    while(scanf("%d%d",&k,&lim)==2){
        base=0;bymask.clear();cost.clear();
        for(int j=0;j<k;j++){scanf("%d",A+j);base|=M(1)<<A[j];}
        for(int id=1;id<sites;id++){
            M B=0;
            for(int j=0;j<k;j++)
                B|=M(1)<<((A[j]-id%p+p)*iv[Y[id]]%p);
            axis_slopes[id]=B;
            if(Y[id]!=1) B|=M(1)<<slope[id][0];
            single[id]=B;
            if(__builtin_popcountll(B|base)<=lim) bymask[B&~base].push_back(id);
        }
        int n=0;
        for(int j=0;j<p;j++)if(!(base&(M(1)<<j)))extra[n++]=j;
        sel[0]=0;height[1]=1;cost[1]=k;
        masks(0,n,lim-k,0);
        vector<pair<M,int>> out(cost.begin(),cost.end());
        sort(out.begin(),out.end());
        for(auto t:out) printf("%llu:%d ",(unsigned long long)t.first,t.second);
        puts("");
    }
}
"""
with TemporaryDirectory() as td:
    exe = str(Path(td)/"planar")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   text=True,input=src,check=True)
    for k in (5,4,3):
        R = list(reps(k))
        inp = "".join(f"{k} 8 "+" ".join(map(str,A))+"\n" for A in R)
        lines = subprocess.check_output([exe],input=inp,text=True).splitlines()
        assert len(lines)==len(R)
        rows = [tuple(tuple(map(int,t.split(":"))) for t in l.split()) for l in lines]
        catalog = sorted(set(rows))
        index = {x:i for i,x in enumerate(catalog)}
        table = [index[x] for x in rows]
        print("k",k,"axis orbits",len(R),"profile signatures through d=8",len(catalog))
        for d in range(k,9):
            def pop(key):
                return sum(key>>(6*s)&63 for s in range(k))
            caps = [max(pop(key) for key,v in row if v<=d) for row in rows]
            print(" d",d,"capacity histogram",sorted(Counter(caps).items()))
        payload = json.dumps([catalog,table],separators=(",",":")).encode()
        print("local catalog+orbit mapping, zlib/base85:",
              base64.b85encode(zlib.compress(payload,9)).decode(),flush=True)
```
