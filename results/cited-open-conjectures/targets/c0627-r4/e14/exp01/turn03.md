```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = __uint128_t;
using V = vector<int>;
using Layers = array<U,13>;
const U ALL = (U(1)<<81)-1;
const int pw[] = {1,3,9,27,81};
int A[81][81], N[81];
U digit[4][3];
U bit(int x) { return U(1)<<x; }
int low(U a) {
    return uint64_t(a) ? __builtin_ctzll(uint64_t(a))
                       : 64+__builtin_ctzll(uint64_t(a>>64));
}
int pop(U a) {
    return __builtin_popcountll(uint64_t(a))+__builtin_popcountll(uint64_t(a>>64));
}
U shift3(U a,int x) {
    for(int j=0,s=1;x;j++,s*=3,x/=3) {
        if(x%3==1) a=((a&(digit[j][0]|digit[j][1]))<<s)|((a&digit[j][2])>>(2*s));
        if(x%3==2) a=((a&(digit[j][1]|digit[j][2]))>>s)|((a&digit[j][0])<<(2*s));
    }
    return a;
}
void put(Layers &s,int x,int newsize) {
    for(int i=newsize;i;i--) s[i]|=shift3(s[i-1],x);
}
Layers layers(const V &d,const V &u) {
    Layers s{}; s[0]=1; int n=0;
    for(int x:d) {put(s,x,++n); put(s,x,++n);}
    for(int x:u) put(s,x,++n);
    return s;
}
U allowed(const V &p,int size) {
    U m=bit(size)-1;
    for(int x:p) {
        m &= ~bit(x);
        for(int y:p) if(x!=y) m &= ~bit(N[A[x][y]]);
    }
    return m;
}
U extendmask(U m,const V &p,int x) {
    for(int y:p) m &= ~bit(N[A[x][y]]);
    return m;
}
V frame(int s) {
    V f={0}; for(int i=0;i<s;i++) f.push_back(pw[i]); return f;
}
void show(const char *label,const V &v) {
    printf(" %s=[",label);
    for(size_t i=0;i<v.size();i++) printf("%s%d",i?",":"",v[i]);
    printf("]");
}
bool four(const Layers &s,V &y) {
    if((s[12]|s[3])&1) return false;
    U a=ALL&~(s[10]|s[1]), h4=ALL&~s[8], h6=ALL&~s[6], h8=ALL&~s[4];
    if(!a || !h4 || !h6 || !h8) return false;
    while(a) {
        int i=low(a); U b=a&shift3(h4,N[i]); a&=a-1;
        while(b) {
            int j=low(b), ij=A[i][j];
            U c=b&shift3(h4,N[j])&shift3(h6,N[ij]); b&=b-1;
            while(c) {
                int k=low(c);
                U w=c&shift3(h4,N[k])&shift3(h6,N[A[i][k]])
                     &shift3(h6,N[A[j][k]])&shift3(h8,N[A[ij][k]]);
                if(w) {y={i,j,k,low(w)}; return true;}
                c&=c-1;
            }
        }
    }
    return false;
}

// Find the other orbit in the previous census. With at most four doubles,
// normalize a frame in their span and complete it with singles.
V otherD,otherU;
long long leaves;
bool singles(const V &d,V &u,V &p,U m,int left,const Layers &s) {
    if(s[6]==ALL) return false;
    if(!left) {
        ++leaves; V y;
        if(!four(s,y)) return false;
        otherD=d; otherU=u;
        printf("second four-six survivor:"); show("D",d); show("U",u); show("y",y);
        puts(""); fflush(stdout); return true;
    }
    while(pop(m)>=left) {
        int x=low(m); m&=m-1;
        U next=extendmask(m,p,x);
        Layers t=s; put(t,x,13-left);
        u.push_back(x); p.push_back(x);
        if(singles(d,u,p,next,left-1,t)) return true;
        p.pop_back(); u.pop_back();
    }
    return false;
}
bool lookup() {
    for(int d=4;d>=0;--d) {
        leaves=0;
        for(int sd=3;sd<=4;sd++) {
            for(int t=max(0,d-2);t<=max(0,d-1);t++) {
                if(t>sd) continue;
                vector<V> bases;
                if(!d) bases.push_back({});
                else {
                    V f=frame(t);
                    if(int(f.size())==d) bases.push_back(f);
                    else if(int(f.size())+1==d) {
                        U a=allowed(f,pw[t]);
                        while(a) {
                            int x=low(a); a&=a-1;
                            V b=f; b.push_back(x); bases.push_back(b);
                        }
                    }
                }
                for(const V &b:bases) {
                    V u;
                    if(!d) u=frame(sd);
                    else for(int i=t;i<sd;i++) u.push_back(pw[i]);
                    V p=b; p.insert(p.end(),u.begin(),u.end());
                    int left=12-2*d-int(u.size());
                    if(left>=0 && singles(b,u,p,allowed(p,pw[sd]),left,layers(b,u)))
                        return true;
                }
            }
        }
        printf("lookup finished doubles=%d, leaves after full-layer pruning=%lld\n",d,leaves);
        fflush(stdout);
    }
    return false;
}

bool bad[13][13][81];
struct Fill {int j,l,v;};
Fill fillframe[3][81];
V carriers,firstLive;
long long tried[17],rejected[17],terminal;
int certJ,certL,certV;
V digits,cert;
bool obstruction(int i,int last,int mass,int opp,int sum,int supp) {
    if(i==last) {
        Fill f=fillframe[mass%3][sum];
        int j=(mass+f.j)/3, l=(opp+f.l)/3, v=A[supp][f.v];
        if(!bad[j][l][v]) return false;
        certJ=j; certL=l; certV=v;
        return true;
    }
    int x=carriers[i];
    for(int c=0;c<3;c++) {
        digits[i]=c;
        if(obstruction(i+1,last,mass+c,opp+(3-c)%3,
                       A[sum][c==0?0:c==1?x:N[x]],c?A[supp][x]:supp))
            return true;
    }
    return false;
}
bool closes(int last) {
    // Normalize the last nonzero digit to 1; negation checks both signs.
    int x=carriers[last];
    digits.assign(last+1,0); digits[last]=1;
    if(!obstruction(5,last,1,2,x,x)) return false;
    if(cert.empty()) {
        int sum=0,m=0;
        for(int i=5;i<=last;i++) {
            int c=digits[i]; m+=c;
            sum=A[sum][c==0?0:c==1?carriers[i]:N[carriers[i]]];
        }
        for(int i=0;i<4;i++) {digits[i+1]=N[sum]/pw[i]%3; m+=digits[i+1];}
        digits[0]=(3-m%3)%3;
        cert=digits;
        printf("first paired obstruction:"); show("carriers",carriers); show("c",cert);
        printf(" j=%d ell=%d v=%d\n",certJ,certL,certV);
    }
    return true;
}
void extend(U m) {
    int n=carriers.size();
    if(n==16) {++terminal; if(firstLive.empty()) firstLive=carriers; return;}
    while(pop(m)>=16-n) {
        int x=low(m); m&=m-1;
        U next=extendmask(m,carriers,x);
        if(pop(next)<15-n) continue;
        carriers.push_back(x); ++tried[n+1];
        if(closes(n)) ++rejected[n+1]; else extend(next);
        carriers.pop_back();
    }
}
void test(const V &d,const V &u) {
    Layers s=layers(d,u); V y;
    if(!four(s,y)) {puts("ERROR: not a four-six survivor"); return;}
    U h[13];
    for(int j=0;j<=12;j++) h[j]=ALL&~(s[12-j]|(j<=3?s[3-j]:0));
    for(int j=0;j<=12;j++) for(int l=0;l<=12;l++) {
        U possible=0;
        for(U z=h[j];z;z&=z-1) possible|=shift3(h[l],low(z));
        for(int v=0;v<81;v++) bad[j][l][v]=!(possible&bit(N[v]));
    }
    printf("extension test:"); show("D",d); show("U",u);
    printf(" holes="); for(U z:h) printf("%d,",pop(z)); puts(""); fflush(stdout);
    // A three-dimensional affine space is three planes, each containing
    // at most four cap points. Thus a 16-cap extends a 3-frame to a 4-frame.
    // The stabilizer fixing the 3-space pointwise is transitive off it.
    carriers=frame(4);
    for(const V *v:{&d,&u}) for(int x:*v)
        if(find(carriers.begin(),carriers.end(),x)==carriers.end()) carriers.push_back(x);
    fill(tried,tried+17,0); fill(rejected,rejected+17,0);
    terminal=0; firstLive.clear(); cert.clear();
    bool killed=false;
    for(int i=5;i<int(carriers.size());i++) if(closes(i)) {killed=true; break;}
    if(!killed) extend(allowed(carriers,81));
    printf("root rejected=%d; size:tested/paired-rejected",killed);
    for(int n=6;n<=16;n++) if(tried[n]) printf(" %d:%lld/%lld",n,tried[n],rejected[n]);
    printf("; pair-live full caps=%lld",terminal);
    if(terminal) show("first",firstLive);
    puts(""); fflush(stdout);
}
int main() {
    for(int x=0;x<81;x++) {
        for(int i=0;i<4;i++) digit[i][x/pw[i]%3]|=bit(x);
        for(int y=0;y<81;y++) {
            int z=0; for(int i=0;i<4;i++) z+=pw[i]*((x/pw[i]%3+y/pw[i]%3)%3);
            A[x][y]=z; if(z==0) N[x]=y;
        }
    }
    for(int m=0;m<3;m++) for(int x=0;x<81;x++) {
        int a=0,b=0,v=0;
        for(int i=0;i<4;i++) {
            int c=N[x]/pw[i]%3; a+=c; b+=(3-c)%3; if(c) v+=pw[i];
        }
        int c=(3-(m+a)%3)%3;
        fillframe[m][x]={a+c,b+(3-c)%3,v};
    }
    test({0,1,3,9,27},{13,31});
    if(lookup()) test(otherD,otherU);
    else puts("ERROR: second orbit not recovered");
}
"""
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    cpp, exe = Path(td)/"pairs.cpp", Path(td)/"pairs"
    cpp.write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=275)
```
