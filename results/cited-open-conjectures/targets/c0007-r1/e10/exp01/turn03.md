```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Generate the full local catalogues, not just deletions of 12-vertex masks.
# The executable and its inputs are local to this run.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
using namespace std;
using U = unsigned;
using L = uint64_t;
using Wide = unsigned __int128;

U adj[14], cols[14];
L countN[14], hist[14][80], rooted[14][6];
map<pair<int,int>,L> sig[14][6]; // (blue edges, private red matching number)
U low(int k) { return (1u<<k)-1; }
int pop(U a) { return __builtin_popcount(a); }
int matchnum(U s) {
    if (!s) return 0;
    int i=__builtin_ctz(s);
    s ^= 1u<<i;
    int best=matchnum(s);
    for (U z=s&adj[i]; z; z&=z-1) {
        best=max(best,1+matchnum(s^(z&-z)));
        if (best==(1+pop(s))/2) break;
    }
    return best;
}
void visit(int n, int red, U hasRightBlue, U starts);
void append(int n, int red, U hasRightBlue, U starts, U rs) {
    U bs=low(n)^rs;
    // New b<c<d<e with be,ce,cd blue and e=n: choose the largest
    // eligible c. hasRightBlue at this point only knows edges before e.
    U cs=bs&hasRightBlue;
    U newStarts=starts | (cs ? bs&low(31-__builtin_clz(cs)) : 0u);
    adj[n]=rs;
    for (U z=rs; z; z&=z-1) adj[__builtin_ctz(z)] |= 1u<<n;
    cols[n]=rs;
    visit(n+1,red+pop(rs),hasRightBlue|bs,newStarts);
    for (U z=rs; z; z&=z-1) adj[__builtin_ctz(z)] ^= 1u<<n;
}
void column(int n,int red,U right,U starts,int i,U rs,U canRed,bool seenBlue) {
    if (i==n) { append(n,red,right,starts,rs); return; }
    U b=1u<<i;
    // A new AP6 must end in the new maximum f (in vertex order).
    // Forbid blue bf precisely if an earlier af is blue and b is a start.
    if (!seenBlue || !(starts&b))
        column(n,red,right,starts,i+1,rs,canRed,true);
    if ((canRed&b) && pop(rs)<5)
        column(n,red,right,starts,i+1,rs|b,canRed&~adj[i],seenBlue);
}
void visit(int n,int red,U right,U starts) {
    countN[n]++;
    int blue=n*(n-1)/2-red;
    hist[n][blue]++;
    if (n>=10 && n<=12) {
        for (int r=0;r<n;r++) {
            int c=pop(adj[r]);
            if (c<3 || c>5) continue;
            rooted[n][c]++;
            U priv=low(n) & ~(adj[r] | (1u<<r));
            sig[n][c][{blue,matchnum(priv)}]++;
        }
    }
    if (n==13) return;
    // Triangle-free red implies each red neighbourhood is a blue clique,
    // so no red degree can exceed five in an AP6 avoider.
    U canRed=low(n);
    for (int i=0;i<n;i++) if (pop(adj[i])>=5) canRed ^= 1u<<i;
    column(n,red,right,starts,0,0,canRed,false);
}
string dec(Wide x) {
    if (!x) return "0";
    string s;
    for (;x;x/=10) s.push_back('0'+int(x%10));
    reverse(s.begin(),s.end());
    return s;
}
int main() {
    visit(0,0,0,0);
    for (int n=1;n<=13;n++) {
        cout<<"n "<<n<<" ordered masks "<<countN[n];
        if(n>=10) {
            cout<<" blue histogram";
            for(int i=0;i<80;i++) if(hist[n][i]) cout<<" "<<i<<":"<<hist[n][i];
            cout<<" roots(c=3,4,5) "<<rooted[n][3]<<","<<rooted[n][4]<<","<<rooted[n][5];
        }
        cout<<endl;
    }
    assert(countN[12]==301 && hist[12][37]==30 && hist[12][38]==271);
    assert(countN[13]==0);
    for (int d=5;d<=6;d++) for (int e=d;e<=7;e++) for (int p=0;p<=2;p++) {
        int c=16-d-e+p, a=17-d, b=17-e;
        if(c>5) continue;
        Wide total=0, pass=0;
        map<int,Wide> slack;
        for(auto A:sig[a][c]) for(auto B:sig[b][c]) {
            Wide w=Wide(A.second)*B.second;
            total+=w;
            // Each pair of disjoint-matching edges (one per private set)
            // needs a blue crossing edge; these four-edge demands are disjoint.
            // Edges incident to the p outsiders contribute at least
            // pd-binomial(p,2), disjoint from all private crossings.
            int lb=A.first.first+B.first.first-c*(c-1)/2
                   +A.first.second*B.first.second+p*d-p*(p-1)/2;
            if(lb<=62) {pass+=w; slack[62-lb]+=w;}
        }
        cout<<"(d,e,p,c) "<<d<<","<<e<<","<<p<<","<<c
            <<" rooted pairs "<<dec(total)<<" passing edge bound "<<dec(pass)
            <<" slack histogram";
        for(auto x:slack) cout<<" "<<x.first<<":"<<dec(x.second);
        cout<<endl;
    }
}
'''
with TemporaryDirectory(prefix="ap6-local-") as tmp:
    wd = Path(tmp)
    (wd/"enum.cc").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    assert cc, "no C++ compiler available"
    subprocess.run([cc,"-std=c++17","-O3","-DNDEBUG","-o",str(wd/"enum"),str(wd/"enum.cc")],
                   check=True)
    subprocess.run([str(wd/"enum")],check=True,timeout=275)
```
