```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <string>
using namespace std;
using Clock = chrono::steady_clock;
const int M=40;
int t,n,w[M],rem[5],answer[M],baseline;
long long nodes,cut1,cut2,leaves;
Clock::time_point deadline;

bool blue(int a,int b) { int d=abs(a-b); return d!=1 && d!=4; }

// z may contain the wildcard 5, representing an unknown member of {a,b}.
// Count an edge as blue only if it is blue for every possible realization.
int longest(const int *z,int m,int a=-1,int b=-1) {
    int right[M]={},best=1;
    for(int i=m-1;i>=0;--i) {
        int left=1;
        right[i]=1;
        for(int j=i+1;j<m;++j) {
            int u=z[i],v=z[j];
            bool ok=(u==5 && v==5) ||
                    (u==5 && (v==a || v==b)) ||
                    (v==5 && (u==a || u==b)) ||
                    (u!=5 && v!=5 && blue(u,v));
            if(ok) {
                int old=left;
                left=max(left,1+right[j]);
                right[j]=max(right[j],1+old);
            }
        }
        best=max(best,left);
    }
    return best;
}

// Positions [0,l) and [r,n) are assigned. Every completion has the
// indicated order after deleting all unassigned vertices outside the clique.
int obstruction(int l,int r) {
    for(int a=0;a<5;++a) {
        int b=(a+2)%5, c[M],rank[M],p=0;
        for(int i=0;i<l;++i) {
            rank[i]=p;
            if(w[i]==a || w[i]==b) c[p++]=w[i];
        }
        int first=p, unknown=rem[a]+rem[b];
        int symbol=rem[a]==0?b:(rem[b]==0?a:5);
        for(int j=0;j<unknown;++j) c[p++]=symbol;
        int last=p;
        for(int i=r;i<n;++i) {
            rank[i]=p;
            if(w[i]==a || w[i]==b) c[p++]=w[i];
        }
        assert(p==2*t);
        auto allowed=[&](int x,int d) {
            auto canRed=[&](int j) {
                return c[j]==5 ? (!blue(x,a) || !blue(x,b)) : !blue(x,c[j]);
            };
            // d is the zero-based rank of x in sorted C union {x}.
            if(d<t) return canRed(2*t-1-d) || (d>0 && canRed(2*t-d));
            if(d==t) return canRed(t);
            return canRed(2*t-d) || canRed(2*t-d+1);
        };
        for(int i=0;i<n;++i) {
            if(i>=l && i<r) continue;
            int x=w[i];
            if(x!=a && x!=b && !allowed(x,rank[i])) return 1;
        }
        for(int x=0;x<5;++x) if(rem[x] && x!=a && x!=b) {
            bool possible=false;
            for(int d=first;d<=last && !possible;++d) possible=allowed(x,d);
            if(!possible) return 1;
        }
    }
    if(l==r) return 0;
    for(int a=0;a<5;++a) {
        int b=(a+2)%5, z[M],m=0;
        for(int i=0;i<l;++i) z[m++]=w[i];
        int symbol=rem[a]==0?b:(rem[b]==0?a:5);
        for(int j=0;j<rem[a]+rem[b];++j) z[m++]=symbol;
        for(int i=r;i<n;++i) z[m++]=w[i];
        if(m>2*t && longest(z,m,a,b)>2*t) return 2;
    }
    return 0;
}

int dfs(int l,int r,bool oriented) {
    if((++nodes%4096)==0 && Clock::now()>=deadline) return -1;
    int bad=obstruction(l,r);
    if(bad==1) {++cut1; return 0;}
    if(bad==2) {++cut2; return 0;}
    if(l==r) {
        ++leaves;
        if(longest(w,n)==2*t) { copy(w,w+n,answer); return 1; }
        return 0;
    }
    bool takeLeft=l<=n-r;
    int pos=takeLeft?l:r-1;
    for(int x=0;x<5;++x) {
        if(!rem[x] || (!l && x!=0) || (!oriented && x>2)) continue;
        w[pos]=x; --rem[x];
        int result=dfs(l+takeLeft,r-!takeLeft,oriented || x!=0);
        ++rem[x];
        if(result) return result;
    }
    return 0;
}

int main() {
    for(t=3;t<=7;++t) {
        n=5*t;
        array<int,5> perm={0,1,2,3,4};
        baseline=n;
        string example;
        do {
            for(int i=0;i<n;++i) w[i]=perm[i/t];
            int h=longest(w,n);
            if(h<baseline) {
                baseline=h; example.clear();
                for(int i=0;i<n;++i) example+=char('0'+w[i]);
            }
        } while(next_permutation(perm.begin(),perm.end()));
        fill(rem,rem+5,t); nodes=cut1=cut2=leaves=0;
        deadline=Clock::now()+chrono::seconds(43);
        int result=dfs(0,n,false);
        cout<<"t="<<t<<" target="<<2*t<<" block-order minimum="<<baseline
            <<" block example="<<example<<" unrestricted="
            <<(result==1?"WITNESS":result==0?"EXHAUSTED":"TIME LIMIT")
            <<" nodes="<<nodes<<" clique+1 cuts="<<cut1
            <<" projected-DP cuts="<<cut2<<" full DP leaves="<<leaves<<endl;
        if(result==1) {
            cout<<"word=";
            for(int i=0;i<n;++i) cout<<answer[i];
            cout<<" exact maximum="<<longest(answer,n)<<endl;
            break;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if cc:
        subprocess.run([cc, "-O3", "-std=c++17", str(p / "search.cpp"),
                        "-o", str(p / "search")], check=True)
        subprocess.run([str(p / "search")], check=True, timeout=250)
    else:
        print("No C++ compiler; use pure-Python SAT encoding next.")
```
