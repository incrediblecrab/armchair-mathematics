```python
from pathlib import Path
import tempfile, subprocess, time
import numpy as np

work = Path(tempfile.mkdtemp(prefix="pairpattern-", dir="."))
src = work / "check.cpp"
exe = work / "check"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
int C[37][6], m, baseN, site[23], put[4], base[19], M[4];
U sm[32];
vector<unsigned char> pass[5];
long long tested, inherited, failed, low, hist[12];
int example[4], exM[4];
bool have;
int idx(U a) { return __builtin_ctz(a); }
U bit(int x) { return U(1)<<x; }

// In a difference class the site pairs are independent bins. A choice
// of k pairs can always be relabelled into a fixed maximal matching.
int matching(U avail, int d, U *pairs) {
    int n=0;
    while(avail) {
        U b=avail&-avail;
        int x=site[idx(b)];
        avail^=b;
        U q=avail & sm[x^d];
        if(!q) { avail &= ~sm[x]; continue; }
        U a=q&-q; avail^=a;
        pairs[n++]=a|b;
    }
    return n;
}
bool four(U mask, int r) {
    int s[9], n=0;
    while(mask) {
        s[n++]=site[idx(mask)];
        mask &= mask-1;
    }
    if(n<4) return false;
    U sums=bit(s[0]^s[1]);
    for(int j=2;j<n-1;j++) {
        int x=s[j]^r;
        for(int k=j+1;k<n;k++)
            if(sums & bit(x^s[k])) return true;
        for(int i=0;i<j;i++) sums |= bit(s[i]^s[j]);
    }
    return false;
}
bool finish(U avail,int d) {
    for(int e=0;e<4;e++) {
        if(M[e]<2 || (d==e && M[d]<7)) continue;
        U p[11];
        int n=matching(avail,e,p);
        for(int i=0;i<n;i++) for(int j=0;j<i;j++)
            if(four(avail^p[i]^p[j],d^e)) return true;
    }
    return false;
}
bool five(U avail,int d,const U *p,int n,int need) {
    if(!need) return finish(avail,d);
    for(int i=0;i<=n-need;i++)
        if(five(avail^p[i],d,p+i+1,n-i-1,need-1)) return true;
    return false;
}
bool full(int l) {
    int n=baseN+2*l;
    fill(sm,sm+32,0);
    for(int j=0;j<baseN;j++) site[j]=base[j];
    for(int j=0;j<l;j++) site[baseN+2*j]=site[baseN+2*j+1]=put[j];
    for(int j=0;j<n;j++) sm[site[j]] |= bit(j);
    U all=bit(n)-1, p[4][11];
    M[0]=l;
    for(int d=1;d<4;d++) M[d]=matching(all,d,p[d]);
    for(int d=1;d<4;d++) if(M[d]>=5 && five(all,d,p[d],M[d],5)) return true;
    return false;
}
int rankof(int l,int skip=-1) {
    int v=0,j=0;
    for(int i=0;i<l;i++) if(i!=skip) {
        v+=C[put[i]+j][j+1]; ++j;
    }
    return v;
}
void placements(int l,int pos,int start) {
    if(pos<l) {
        for(int x=start;x<32;x++) { put[pos]=x; placements(l,pos+1,x); }
        return;
    }
    bool ok=false;
    for(int i=0;i<l;i++) if(pass[l-1][rankof(l,i)]) {ok=true;break;}
    if(l==m && ok) inherited++;
    if(!ok) {
        if(l==m) tested++;
        ok=full(l);
        if(l==m && !ok) {
            failed++;
            int mx=*max_element(M+1,M+4);
            hist[mx]++;
            if(mx<5) low++;
            if(!have || (exM[0]<5 && mx>=5)) {
                have=true; exM[0]=mx;
                copy(M+1,M+4,exM+1); copy(put,put+m,example);
            }
        }
    }
    pass[l][rankof(l)]=ok;
}
int main() {
    for(int i=0;i<37;i++) {
        C[i][0]=1;
        for(int j=1;j<=5 && j<=i;j++) C[i][j]=(i?C[i-1][j-1]+C[i-1][j]:0);
    }
    int id,orbit,w; unsigned long long hh;
    while(cin>>id>>m>>orbit>>hh>>w) {
        U h=U(hh); baseN=0;
        for(int x=0;x<32;x++) if(h&bit(x)) base[baseN++]=x;
        assert(baseN==23-2*m);
        for(int l=0;l<=m;l++) pass[l].assign(C[31+l][l],0);
        inherited=tested=failed=low=0; fill(hist,hist+12,0); have=false;
        for(int l=1;l<=m;l++) if(baseN+2*l>=18) placements(l,0,0);
        assert(inherited+tested==C[31+m][m]);
        cout<<id<<" "<<m<<" "<<orbit<<" "<<hh<<" "<<w<<" "<<inherited<<" "<<tested<<" "<<failed<<" "<<low;
        for(int j=0;j<12;j++) cout<<" "<<hist[j];
        if(have) {
            for(int j=0;j<m;j++) cout<<" "<<example[j];
            for(int j=1;j<4;j++) cout<<" "<<exM[j];
        }
        cout<<endl;
    }
}
''')
subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
cases = np.load("pair_plane_cases.npy")
data = "".join(" ".join(map(str,(i,*row)))+"\n" for i,row in enumerate(cases))
(work/"cases").write_text(data)
print("work:", work, "input rows", len(cases), flush=True)
start = time.monotonic()
with (work/"cases").open() as f, (work/"results").open("w") as out:
    try:
        p = subprocess.run([str(exe.resolve())],stdin=f,stdout=out,timeout=240)
        print("exit:",p.returncode)
    except subprocess.TimeoutExpired:
        print("time slice complete")
rows=[list(map(int,l.split())) for l in (work/"results").read_text().splitlines()]
print("seconds",round(time.monotonic()-start,2),"last finished id",rows[-1][0] if rows else None)
for m in (3,4):
    a=[r for r in rows if r[1]==m]
    print("m",m,"cases",len(a),"placements",sum(r[5]+r[6] for r in a),
          "full-pattern misses",sum(r[7] for r in a),"of which max matching <5",sum(r[8] for r in a))
    if any(r[7] for r in a):
        print("example row: id,m,orbit,h,w,inherited,tested,failed,low,hist[0..11],placement,M[1..3]:",
              next(r for r in a if r[7]))
```
