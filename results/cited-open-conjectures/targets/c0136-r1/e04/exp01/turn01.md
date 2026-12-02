```python
import math
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

P = 7
M = P**23
L = P**11
df = [math.prod(range(1, 2*d + 2, 2)) for d in range(63)]

def residue(q):
    q = Fraction(q)
    return q.numerator * pow(q.denominator, -1, M) % M

def limbs(x):
    return "{%d,%d,%d}" % (x % L, x // L % L, x // L**2)

one = [0] + [residue(Fraction(df[3*g-2], 24**g * math.factorial(g)))
             for g in range(1, 22)]
witness = Fraction(4418012802473031180821050067,
                   120479517427809172526284573778110568202240000000)
assert residue(7**8 * witness) % 49 == 7

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using U = uint64_t;
using Wide = __uint128_t;
struct R { uint32_t l,m,h; };
constexpr U L=1977326743ULL; // 7^11
const R one[]={ONEPOINTS};
const R witness=WITNESS, small=SMALL;
R add(R a,R b) {
    unsigned l=a.l+b.l, m=a.m+b.m, h=a.h+b.h;
    if(l>=L) {l-=L; ++m;}
    if(m>=L) {m-=L; ++h;}
    return {l,m,h>=7?h-7:h};
}
R mul(R a,R b) {
    U u=U(a.l)*b.l, v=u/L+U(a.m)*b.l+U(a.l)*b.m;
    return {unsigned(u%L),unsigned(v%L),
            unsigned((v/L+U(a.m)*b.m+U(a.h)*b.l+U(a.l)*b.h)%7)};
}
R scale(R a,U k) {
    if(k==1) return a;
    if(k<=0xffffffffULL) {
        U u=U(a.l)*k, v=u/L+U(a.m)*k;
        return {unsigned(u%L),unsigned(v%L),unsigned((v/L+U(a.h)*k)%7)};
    }
    return mul(a,{unsigned(k%L),unsigned(k/L%L),unsigned(k/L/L%7)});
}
R half(R a) {
    unsigned h=a.h+7*((a.h^a.m^a.l)&1);
    unsigned m=a.m+(h&1)*L, l=a.l+(m&1)*L;
    return {l/2,m/2,h/2};
}
Wide value(R a) { return a.l+Wide(L)*(a.m+Wide(L)*a.h); }
bool eq(R a,R b) {return a.l==b.l && a.m==b.m && a.h==b.h;}

struct Cache {
    struct Entry {U key=0; R r{};};
    std::vector<Entry> t=std::vector<Entry>(1<<17);
    size_t used=0;
    size_t slot(U k) const {
        U h=k;
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
        h=(h^(h>>27))*0x94d049bb133111ebULL;
        size_t i=(h^(h>>31))&(t.size()-1);
        while(t[i].key && t[i].key!=k) i=(i+1)&(t.size()-1);
        return i;
    }
    void put(U k,R r) {
        if(10*(used+1)>7*t.size()) {
            auto old=std::move(t);
            t=std::vector<Entry>(2*old.size());
            for(auto e:old) if(e.key) t[slot(e.key)]=e;
        }
        t[slot(k)]={k,r}; ++used;
    }
} memo;

// The gaps between consecutive set bits, low to high, are sorted d_i-1
// for the marks d_i>=2. The sentinel alone is the empty multiset.
int gap(U k) {return __builtin_ctzll(k>>1)+1;}
int wt(U k) {return 63-__builtin_clzll(k);}
int count(U k) {return __builtin_popcountll(k)-1;}
U erase(U k,int pos,int w) {
    U lo=(U(1)<<pos)-1;
    return (k&lo)|((k>>w)&~lo);
}
U insert(U k,int w) {
    U q=k; int pos=0;
    while(q!=1) {
        int b=gap(q);
        if(b>=w) break;
        q>>=b; pos+=b;
    }
    U lo=(U(1)<<pos)-1;
    return (k&lo)|(U(1)<<pos)|((k&~lo)<<w);
}
U binom[62][62], tailbits[62][62];
Wide pwr[24];
int vf[63];

R B(U,int=0,int=0);
R extra(U k,int d) {
    if(d<2) return B(k,d==0,d==1);
    return B((k<<(d-1))|1);
}
struct Run {int w,m,pos;};
int runs(U k,Run *r) {
    int nr=0,pos=0;
    while(k!=1) {
        int w=gap(k),m=0;
        do {++m; k>>=w;} while(k!=1 && gap(k)==w);
        r[nr++]={w,m,pos}; pos+=w*m;
    }
    return nr;
}
struct Split {
    const Run *r;
    int x,y;
    R sum{};
    void visit(int i,U left,U right,U multiplicity) {
        if(i<0) {
            if((wt(left)+x+2)%3) return;
            R a=extra(left,x), b=extra(right,y);
            sum=add(sum,scale(mul(a,b),multiplicity));
            return;
        }
        int w=r[i].w,m=r[i].m;
        for(int j=0;j<=m;++j) {
            int k=m-j;
            visit(i-1,(left<<(w*j))|tailbits[w][j],
                      (right<<(w*k))|tailbits[w][k],
                      multiplicity*binom[m][j]);
        }
    }
};
R B(U k,int z,int o) {
    int weight=wt(k)-z, n=count(k)+z+o;
    if(weight%3) return {};
    int g=1+weight/3;
    if(g<0 || !n || 2*g-2+n<=0) return {};
    if(o) {
        if(n==1) return one[1]; // normalized <tau_1>_1 = 1/8
        return scale(B(k,z,o-1),3*(2*g-2+n-1));
    }
    if(!z && n==1) return one[g];
    if(k==1 && z==3) return {1,0,0};
    U key=k|(U(z)<<61);
    auto slot=memo.slot(key);
    if(memo.t[slot].key) return memo.t[slot].r;
    R ans{};
    Run rr[16];
    if(z) {
        int nr=runs(k,rr);
        for(int i=0;i<nr;++i) {
            auto [w,m,pos]=rr[i];
            U t=erase(k,pos,w);
            if(w>1) t=insert(t,w-1);
            ans=add(ans,scale(B(t,z-1,w==1),m*(2*w+3)));
        }
    } else {
        int v=gap(k), d=v+1;
        U rem=k>>v;
        int nr=runs(rem,rr);
        for(int i=0;i<nr;++i) {
            auto [w,m,pos]=rr[i];
            ans=add(ans,scale(B(insert(erase(rem,pos,w),w+v)),m*(2*w+3)));
        }
        R boundary{};
        for(int x=0;2*x<=d-2;++x) {
            int y=d-2-x, zz=(x==0)+(y==0), oo=(x==1)+(y==1);
            U t=rem;
            if(y>=2) t=(t<<(y-1))|1;
            if(x>=2) t=(t<<(x-1))|1;
            R term=B(t,zz,oo);
            Split sp{rr,x,y};
            sp.visit(nr-1,1,1,1);
            term=add(term,sp.sum);
            boundary=add(boundary,x==y?term:add(term,term));
        }
        ans=add(ans,half(boundary));
    }
    memo.put(key,ans);
    return ans;
}

std::unordered_map<U,unsigned char> previous,current;
long long total=0,automatic=0,full=0,unitpivot=0;
void test(U k,int s) {
    ++total;
    unsigned c=0;
    if(s<=7) ++automatic;
    else if(gap(k)==1) {
        // C=7^8 I mod 7. With tau_2 distinguished the handle has
        // genus 20, and nonzero splits have two positive genera <21.
        // T_{2h} bounds their denominator exponent by floor(h/3).
        // Hence only joins survive in C, with coefficient
        // (2b+1)(2b+3)/15 = (2b+1)(2b+3) mod 7.
        ++unitpivot;
        U rem=k>>1;
        Run rr[16]; int nr=runs(rem,rr);
        for(int i=0;i<nr;++i) {
            auto [w,m,pos]=rr[i];
            int a=m*(2*w+3)*(2*w+5)%7;
            if(a) c+=a*previous.at(insert(erase(rem,pos,w),w+1));
        }
        c%=7;
    } else {
        ++full;
        R b=B(k);
        if(value(b)%pwr[s-7]) {
            printf("NONZERO B limbs (base 7^11, low first): %u %u %u; s=%d\n",
                   b.l,b.m,b.h,s);
            c=1;
        }
    }
    if(c) {
        printf("CANDIDATE genus=21 exponents:");
        for(U t=k;t!=1;) {int w=gap(t); printf(" %d",w+1); t>>=w;}
        printf("\n"); fflush(stdout); std::exit(2);
    }
    current.emplace(k,0);
}
void profiles(int w,int n,int smallest,U k,int s) {
    if(!n) {if(!w) test(k,s); return;}
    if(n==1) {
        if(w>=smallest) test(insert(k,w),s+vf[w+1]);
        return;
    }
    for(int j=smallest;j*n<=w;++j)
        profiles(w-j,n-1,j,insert(k,j),s+vf[j+1]);
}
int main() {
    setvbuf(stdout,nullptr,_IOLBF,0);
    for(int m=0;m<=60;++m) {
        binom[m][0]=binom[m][m]=1;
        for(int j=1;j<m;++j) binom[m][j]=binom[m-1][j-1]+binom[m-1][j];
    }
    for(int w=1;w<=60;++w)
        for(int j=1;j*w<=60;++j) tailbits[w][j]=(tailbits[w][j-1]<<w)|1;
    pwr[0]=1;
    for(int i=1;i<=23;++i) pwr[i]=7*pwr[i-1];
    for(int d=1;d<=61;++d) {
        vf[d]=vf[d-1];
        for(int t=2*d+1;t%7==0;t/=7) ++vf[d];
        assert(d==1 || 2*vf[d]<=d-1);
    }
    U known=insert(1,46);
    for(int j=0;j<7;++j) known=insert(known,2);
    assert(eq(B(known),witness));
    assert(eq(B(15),small)); // three unit gaps: <tau_2^3>_2
    puts("Known genus-2 and genus-21 rational checks passed.");
    for(int n=1;n<=60;++n) {
        profiles(60,n,1,1,0);
        previous.swap(current); current.clear();
        if(n<=12 || n%5==0)
            printf("through n=%d: total=%lld automatic=%lld full_DVV=%lld tau2_DVV=%lld states=%zu\n",
                   n,total,automatic,full,unitpivot,memo.used);
    }
    assert(total==966467 && total==automatic+full+unitpivot);
    puts("EXHAUSTED: every 7^8 I vanishes modulo 7; the checked witness has valuation -7.");
}
'''
src = (src.replace("ONEPOINTS", ",".join(map(limbs, one)))
       .replace("WITNESS", limbs(residue(witness * df[3]**7 * df[47])))
       .replace("SMALL", limbs(residue(Fraction(7, 240) * df[2]**3))))
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path / "dvv.cpp").write_text(src)
        subprocess.run([cc, "-O3", "-std=c++17", str(path / "dvv.cpp"),
                        "-o", str(path / "dvv")], check=True)
        try:
            r = subprocess.run([str(path / "dvv")], timeout=275)
            print("native exit:", r.returncode)
        except subprocess.TimeoutExpired:
            print("TIME LIMIT: only the printed completed lengths are certified.")
else:
    from collections import Counter
    v = [next(j for j in range(32) if t % 7**(j+1)) for t in df]
    dp = {(0, 0, False): 1}
    for w in range(1, 61):
        nxt = Counter()
        for (t, s, has2), c in dp.items():
            for j in range((60-t)//w+1):
                nxt[t+j*w, s+j*v[w+1], has2 or (w==1 and j>0)] += c
        dp = nxt
    print("No native compiler; exact root census (not a DVV exhaustion):",
          {group: sum(c for (t,s,h),c in dp.items()
                      if t==60 and ("automatic" if s<=7 else "tau2" if h else "full")==group)
           for group in ("automatic","tau2","full")})
```
