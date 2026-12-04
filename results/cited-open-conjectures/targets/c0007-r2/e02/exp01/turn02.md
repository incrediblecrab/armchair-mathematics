```python
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;

using U = unsigned __int128;
const int M = 36;
int w[M], remn[5], n, t;
U binom[M][M], mass[4];
unsigned long long cuts[4], nodes;
bool blue[6][6];

string dec(U v) {
    if (!v) return "0";
    string s;
    while (v) { s.push_back('0'+v%10); v/=10; }
    reverse(s.begin(),s.end());
    return s;
}

int dp(const int *s,int m) {
    int fromRight[M]={},best=1;
    for(int i=m-1;i>=0;--i) {
        int fromLeft=1;
        fromRight[i]=1;
        for(int j=i+1;j<m;++j) if(blue[s[i]][s[j]]) {
            int old=fromLeft;
            fromLeft=max(fromLeft,fromRight[j]+1);
            fromRight[j]=max(fromRight[j],old+1);
        }
        best=max(best,fromLeft);
    }
    return best;
}

int obstruction(int l,int r) {
    for(int a=0;a<5;++a) {
        int b=(a+2)%5, c[M],rank[M],p=0;
        for(int i=0;i<l;++i) {
            rank[i]=p;
            if(w[i]==a || w[i]==b) c[p++]=w[i];
        }
        int first=p;
        int symbol=!remn[a]?b:(!remn[b]?a:5);
        for(int j=0;j<remn[a]+remn[b];++j) c[p++]=symbol;
        int last=p;
        for(int i=r;i<n;++i) {
            rank[i]=p;
            if(w[i]==a || w[i]==b) c[p++]=w[i];
        }
        assert(p==2*t);
        auto allowed=[&](int x,int d) {
            auto redPossible=[&](int q) {
                return c[q]==5 ? (!blue[x][a] || !blue[x][b]) : !blue[x][c[q]];
            };
            if(d<t) return redPossible(2*t-1-d) || (d && redPossible(2*t-d));
            if(d==t) return redPossible(t);
            return redPossible(2*t-d) || redPossible(2*t-d+1);
        };
        for(int i=0;i<l;++i)
            if(w[i]!=a && w[i]!=b && !allowed(w[i],rank[i])) return 1;
        for(int i=r;i<n;++i)
            if(w[i]!=a && w[i]!=b && !allowed(w[i],rank[i])) return 1;
        for(int x=0;x<5;++x) if(remn[x] && x!=a && x!=b) {
            int d=first;
            while(d<=last && !allowed(x,d)) ++d;
            if(d>last) return 1;
        }
    }
    if(l==r) return dp(w,n)>2*t ? 3 : 0;
    for(int a=0;a<5;++a) {
        int b=(a+2)%5, s[M],p=0;
        int count=remn[a]+remn[b];
        if(l+n-r+count<=2*t) continue;
        for(int x=0;x<5;++x)
            blue[5][x]=blue[x][5]=blue[x][a] && blue[x][b];
        blue[5][5]=true;
        for(int i=0;i<l;++i) s[p++]=w[i];
        int symbol=!remn[a]?b:(!remn[b]?a:5);
        for(int h=0;h<count;++h) s[p++]=symbol;
        for(int i=r;i<n;++i) s[p++]=w[i];
        if(dp(s,p)>2*t) return 2;
    }
    return 0;
}

bool search(int l,int r,bool oriented) {
    ++nodes;
    int bad=obstruction(l,r);
    if(bad) {
        ++cuts[bad];
        U m=1;
        int remaining=r-l;
        for(int x:remn) { m*=binom[remaining][x]; remaining-=x; }
        assert(!remaining);
        int orbit=oriented?10:(l?5:1);
        mass[bad]+=m*orbit;
        return false;
    }
    if(l==r) return true;
    bool left=l<=n-r;
    for(int x=0;x<5;++x) {
        if(!remn[x] || (!l && x!=0) || (!oriented && x>2)) continue;
        w[left?l:r-1]=x; --remn[x];
        if(search(l+left,r-!left,oriented || x!=0)) return true;
        ++remn[x];
    }
    return false;
}

int main() {
    for(int i=0;i<M;++i) {
        binom[i][0]=binom[i][i]=1;
        for(int j=1;j<i;++j) binom[i][j]=binom[i-1][j]+binom[i-1][j-1];
    }
    for(int i=0;i<5;++i) for(int j=0;j<5;++j)
        blue[i][j]=abs(i-j)!=1 && abs(i-j)!=4;
    for(t=3;t<=7;++t) {
        n=5*t;
        fill(remn,remn+5,t); fill(mass,mass+4,0); fill(cuts,cuts+4,0); nodes=0;
        if(search(0,n,false)) {
            cout<<"WITNESS "<<t<<" ";
            for(int i=0;i<n;++i) cout<<w[i];
            cout<<" "<<dp(w,n)<<endl;
            break;
        }
        cout<<"EXHAUSTED "<<t<<" "<<nodes;
        for(int i=1;i<=3;++i) cout<<" "<<cuts[i]<<":"<<dec(mass[i]);
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "cover.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "cover.cpp"), "-o", str(p / "cover")], check=True)
    with subprocess.Popen([str(p / "cover")], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line.strip(), flush=True)
            fields = line.split()
            if fields[0] == "EXHAUSTED":
                t = int(fields[1])
                sizes = [int(f.split(":")[1]) for f in fields[3:]]
                total = math.factorial(5*t) // math.factorial(t)**5
                assert sum(sizes) == total
                print("Verified covered labelled words:", total, flush=True)
            else:
                from functools import cache
                t, w = int(fields[1]), list(map(int, fields[2]))
                assert [w.count(i) for i in range(5)] == [t]*5
                @cache
                def tail(i, j):
                    between = range(min(i,j)+1, max(i,j))
                    return 1 + max((tail(j,h) for h in between if (w[j]-w[h])%5 in (0,2,3)), default=0)
                h = max(1+tail(i,j) for i in range(len(w)) for j in range(i+1,len(w))
                        if (w[i]-w[j])%5 in (0,2,3))
                assert h == int(fields[3]) == 2*t
                print("Independently verified longest path:", h)
        assert proc.wait() == 0
```
