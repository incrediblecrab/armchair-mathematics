```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test whether bounded first/last occurrence information rules out *all*
# larger t. Each profile lists the first h occurrences of each label from
# its end, omitting any later occurrences of that label.
src = r'''
#include <algorithm>
#include <chrono>
#include <iostream>
using namespace std;
using Clock=chrono::steady_clock;
const int M=31;
int h,L[M],R[M],lc[5],rc[5];
long long nodes,cut;
Clock::time_point deadline;

bool blue(int x,int y) { return abs(x-y)!=1 && abs(x-y)!=4; }

// Stop at the h-th occurrence of either clique label. Up to here, no
// unrecorded clique vertex was skipped. The two shells are disjoint:
// each uses at most 2h-1 clique vertices and t >= 2h. If a shell does
// not end in a clique vertex, cross-shell physical overlap could occur;
// trim that shell to its last known clique vertex before using it.
int shell(const int *s,int len,int a,int b,int *used,int *next) {
    int ca=0,cb=0,m=0;
    used[0]=0;
    for(int k=1;k<=len;++k) {
        ca+=(s[k]==a); cb+=(s[k]==b);
        used[k]=ca+cb;
        if(s[k]==a || s[k]==b) m=k;
        if(ca==h || cb==h) break;
    }
    next[m]=-1;
    for(int i=m-1;i>=0;--i)
        next[i]=(s[i+1]==a || s[i+1]==b)?s[i+1]:next[i+1];
    return m;
}

bool forced(int nl,int nr) {
    for(int a=0;a<5;++a) {
        int b=(a+2)%5,cu[M],cv[M],nu[M],nv[M];
        int l=shell(L,nl,a,b,cu,nu), r=shell(R,nr,a,b,cv,nv);
        auto connects=[&](int x,int y) {
            return y==-1 ? blue(x,a)&&blue(x,b) : blue(x,y);
        };
        // Build a blue path alternating between the two exposed shells.
        // If it uses more vertices than the number of clique vertices
        // consumed, try to append every unconsumed clique vertex.
        int col[M]={};
        for(int i=1;i<=l;++i) {
            int row=1;
            if(row>cu[i] && connects(L[i],nv[0])) return true;
            for(int j=1;j<=r;++j) if(blue(L[i],R[j])) {
                int right=row+1, left=col[j]?col[j]+1:0;
                int spent=cu[i]+cv[j];
                if((right>spent && connects(R[j],nu[i])) ||
                   (left>spent && connects(L[i],nv[j]))) return true;
                row=max(row,left);
                col[j]=max(col[j],right);
            }
        }
    }
    return false;
}
int dfs(int l,int r,bool oriented) {
    ++nodes;
    if(nodes%4096==0 && Clock::now()>deadline) return -1;
    if(forced(l,r)) {++cut; return 0;}
    if(l==5*h && r==5*h) return 1;
    bool left=l<=r;
    for(int x=0;x<5;++x) {
        int &v=left?lc[x]:rc[x];
        if(v==h || (!l && x!=0) || (!oriented && x>2)) continue;
        (left?L[l+1]:R[r+1])=x;
        ++v;
        int ret=dfs(l+left,r+!left,oriented||x!=0);
        --v;
        if(ret) return ret;
    }
    return 0;
}
int main() {
    for(h=1;h<=4;++h) {
        nodes=cut=0;
        deadline=Clock::now()+chrono::seconds(35);
        int res=dfs(0,0,false);
        cout<<"h="<<h<<" t>="<<2*h<<" nodes="<<nodes<<" forced="<<cut;
        if(res==0) { cout<<" ALL PROFILES FORCE A PATH"<<endl; break; }
        if(res==-1) cout<<" TIME LIMIT"<<endl;
        else {
            cout<<" surviving left=";
            for(int i=1;i<=5*h;++i) cout<<L[i];
            cout<<" right (outside inward)=";
            for(int i=1;i<=5*h;++i) cout<<R[i];
            cout<<endl;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "profiles.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"), "-std=c++17",
                    "-O3", str(p / "profiles.cpp"), "-o", str(p / "profiles")], check=True)
    subprocess.run([str(p / "profiles")], check=True, timeout=165)
```
