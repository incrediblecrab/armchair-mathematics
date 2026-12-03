```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import os, shutil, subprocess, tempfile

@lru_cache(None)
def comp(t, n=4):
    if n == 1:
        return ((t,),)
    return tuple((i,) + z for i in range(t+1) for z in comp(t-i,n-1))

def bump(x,j,s):
    return x[:j] + (x[j]+s,) + x[j+1:]

def stack(p,K,b):
    def ok(k,v):
        return all(k[j] or v[j]<=p[j] for j in range(4))
    C = [(k,v) for k in comp(K) for v in comp(b) if ok(k,v)]
    I = {c:i for i,c in enumerate(C)}
    rows = []
    for s in range(1,K+1):
        for h in range(b+1):
            for a in comp(K-s):
                for u in comp(b-h):
                    if ok(a,u):
                        rows.append(tuple(I[bump(a,j,s),bump(u,j,h)] for j in range(4))+a)
    return len(C),rows

src = r'''
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <utility>
using namespace std;
constexpr int P=65537;
int main() {
    ios::sync_with_stdio(false);
    int n,m,R,ns;
    cin>>n>>m>>R>>ns;
    vector<array<int,8>> H(m);
    for(auto &row:H) for(int &x:row) cin>>x;
    vector<int> inv(P); inv[1]=1;
    for(int i=2;i<P;++i) inv[i]=P-(long long)(P/i)*inv[P%i]%P;
    for(int sample=0;sample<ns;++sample) {
        array<int,4> r; for(int &x:r) cin>>x;
        vector<vector<pair<int,int>>> E(n);
        vector<char> taken(n);
        vector<int> z(n),rows,cols;
        int det=1;
        for(int i=0;i<m;++i) {
            fill(z.begin(),z.end(),0);
            const auto &v=H[i];
            for(int j=0;j<4;++j) z[v[j]]=1+r[j]+11*v[4+j];
            for(int c=*min_element(v.begin(),v.begin()+4);c<n;++c) {
                int t=z[c];
                if(!t) continue;
                if(!taken[c]) {
                    taken[c]=1;
                    rows.push_back(i); cols.push_back(c);
                    det=(long long)det*t%P;
                    if((int)rows.size()==R+1) {
                        cout<<"JUMP "<<sample<<" "<<det<<"\n";
                        for(int x:rows) cout<<x<<" ";
                        cout<<"\n";
                        for(int x:cols) cout<<x<<" ";
                        cout<<"\n";
                        return 0;
                    }
                    for(int d=c+1;d<n;++d) if(z[d])
                        E[c].emplace_back(d,(long long)z[d]*inv[t]%P);
                    break;
                }
                for(auto dw:E[c]) {
                    int &x=z[dw.first];
                    x-=(long long)t*dw.second%P;
                    if(x<0) x+=P;
                }
            }
        }
        cout<<rows.size()<<"\n";
    }
}
'''

known = {(2,False,4):265,(2,False,5):451,(3,False,4):485,(3,False,5):828,
         (2,True,4):340,(2,True,5):556,(3,True,4):690,(3,True,5):1116}
with tempfile.TemporaryDirectory() as d:
    cc = next((shutil.which(x) for x in ('c++','g++','clang++') if shutil.which(x)),None)
    if not cc:
        raise RuntimeError("C++ compiler unavailable")
    exe = os.path.join(d,'screen')
    subprocess.run([cc,'-O3','-std=c++11','-x','c++','-','-o',exe],input=src,text=True,check=True)
    count=0
    for b in (2,3):
        for high in (False,True):
            p=(b,b,b,b) if high else (0,1,b,b)
            samples=[r for r in combinations(range(11),4) if tuple(min(x,b) for x in r)==p]
            for K in (4,5):
                R=known[b,high,K]
                n,H=stack(p,K,b)
                data='\n'.join(' '.join(map(str,row)) for row in
                               [(n,len(H),R,len(samples)),*H,*samples])
                lines=subprocess.run([exe],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
                jump=next((i for i,line in enumerate(lines) if line.startswith("JUMP")),None)
                if jump is not None:
                    _,i,det=lines[jump].split()
                    print("JUMP",samples[int(i)],"b,K,R =",b,K,R,"det mod 65537 =",det)
                    print("zero-based rows:",lines[jump+1],"\nzero-based cols:",lines[jump+2])
                    raise SystemExit
                ranks=Counter(map(int,lines))
                assert sum(ranks.values())==len(samples)
                count+=len(samples)
                print("cutoff",p,"b,K",b,K,"exact classical rank",R,
                      "q=1 mod 65537 rank histogram",dict(ranks),flush=True)
    print("Total distinct ordered-up-to-permutation parameter blocks screened:",count)
```
