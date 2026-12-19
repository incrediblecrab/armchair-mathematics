```python
# Split a putative P into halves A,B of length 12, distributing each site's
# copies as evenly as possible. If both six-term sumsets have size >=25,
# their sum is all of C7^2. Enumerate the necessarily smaller half first.
import base64, collections, pathlib, shutil, subprocess, tempfile, zlib

work = pathlib.Path(tempfile.mkdtemp(prefix="egz7_"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <set>
#include <string>
using namespace std;
using U=uint64_t;
using DP=array<U,7>;
constexpr U ALL=(U(1)<<49)-1;
U nowrap[7];
int coord[49], mults[49], inv7[]={0,1,4,5,2,3,6};
set<string> catalogue;
unsigned long long nodes=0, leaves=0;
int mod7(int x){return (x%7+7)%7;}
U shift7(U v,int g){
    int x=g%7,y=7*(g/7);
    U w=((v&nowrap[x])<<x)|((v&~nowrap[x])>>(7-x));
    return ((w<<y)&ALL)|(w>>(49-y));
}
int det(int x,int y,int X,int Y){return mod7(x*Y-X*y);}
void store(int r){
    ++leaves;
    string best(12,char(100));
    for(int i=0;i<r;++i) if(mults[i]==mults[0])
    for(int j=0;j<r;++j) if(i!=j && mults[j]==mults[1]){
        int a=coord[i], b=coord[j];
        int x=b%7-a%7,y=b/7-a/7;
        auto determinant=[&](int c){return det(x,y,c%7-a%7,c/7-a/7);};
        int top=0;
        for(int k=0;k<r;++k) if(determinant(coord[k])) top=max(top,mults[k]);
        for(int c=0;c<49;++c){
            int d=determinant(c);
            if(!d) continue;
            if(top){
                bool ok=false;
                for(int k=0;k<r;++k) if(coord[k]==c && mults[k]==top) ok=true;
                if(!ok) continue;
            }
            string s;
            for(int k=0;k<r;++k){
                int X=coord[k]%7-a%7,Y=coord[k]/7-a/7;
                int u=det(X,Y,c%7-a%7,c/7-a/7)*inv7[d]%7;
                int v=det(x,y,X,Y)*inv7[d]%7;
                s.append(mults[k],char(7*v+u));
            }
            sort(s.begin(),s.end());
            best=min(best,s);
            if(!top) break;
        }
    }
    catalogue.insert(best);
}
void dfs(int n,int r,U used,bool flat,const DP &old){
    ++nodes;
    if(n==12){store(r);return;}
    int last=r?mults[r-1]:6;
    for(int m=min(last,12-n);m>=1;--m){
        int lo=r==1?1:0,hi=r==0?0:r==1?1:flat?7:48;
        if(r && m==last) lo=max(lo,coord[r-1]+1);
        for(int g=lo;g<=hi;++g){
            U bit=U(1)<<g;
            if(used&bit) continue;
            DP v=old;
            for(int s=1;s<=m;++s)
                for(int k=min(6,n+s);k>=1;--k) v[k]|=shift7(v[k-1],g);
            if(__builtin_popcountll(v[(n+m)/2])>24) continue;
            coord[r]=g;mults[r]=m;
            dfs(n+m,r+1,used|bit,flat && g<7,v);
        }
    }
}
int main(){
    for(int x=0;x<7;++x) for(int g=0;g<49;++g)
        if(g%7+x<7) nowrap[x]|=U(1)<<g;
    DP v{};v[0]=1;
    dfs(0,0,0,true,v);
    fprintf(stderr,"visited=%llu anchored_leaves=%llu affine_classes=%zu\n",
            nodes,leaves,catalogue.size());
    for(const string &s:catalogue) fwrite(s.data(),1,12,stdout);
}
'''
(work/"halves.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", str(work/"halves.cpp"), "-o", str(work/"halves")], check=True)
run = subprocess.run([str(work/"halves")], capture_output=True, check=True, timeout=260)
raw = run.stdout
assert len(raw)%12 == 0
(work/"halves.bin").write_bytes(raw)
hist = collections.Counter()
for i in range(0,len(raw),12):
    a=raw[i:i+12]
    hist[len(set(a))]+=1
print(run.stderr.decode().strip())
print("classes by support", sorted(hist.items()))
print("workspace",work,"compressed catalogue bytes",len(zlib.compress(raw,9)))
```
