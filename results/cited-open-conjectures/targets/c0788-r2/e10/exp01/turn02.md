```python
from pathlib import Path
import subprocess, shutil, time

w = Path("/tmp/harborth16-y3jed7ek")
base = (w / "sieve.cpp").read_text()
cc = shutil.which("g++") or shutil.which("clang++")

# For a height-cancelling occupancy k, rule out horizontal stabilizers of
# index 4,8,16 using the row-mask minima. Then avoiding zero requires EVERY
# choice in this occupancy to have odd horizontal sum: the only remaining
# possible proper nonempty sumset is the odd coset. Thus each partially used
# row must be monochromatic mod 2. Full rows contribute their total parity.
extra = r'''
struct Sys {
    uint64_t p[32]{};
    bool add(uint64_t a) {
        while(uint32_t(a)){
            int i=__builtin_ctz(uint32_t(a));
            if(!p[i]) {p[i]=a;return true;}
            a^=p[i];
        }
        return !a;
    }
    bool accepts(uint32_t bits) const {
        for(auto a:p) if(a && (__builtin_parity(uint32_t(a)&bits)!=int(a>>32))) return false;
        return true;
    }
};
const uint64_t rhs=uint64_t(1)<<32;
struct R {int c,y;};
struct PS {
    vector<R> rows;
    int tail[17]{}, pick[17]{}, mono=0;
    Sys sys;
    int witnesses=0;
    PS(){
        for(int y=0;y<16;y++) if(h[y]) rows.push_back({h[y],y});
        sort(rows.begin(),rows.end(),[](R a,R b){return a.c>b.c;});
        for(int i=int(rows.size())-1;i>=0;i--){
            tail[i]=tail[i+1]+rows[i].c;
            if(rows[i].c==16) sys.add(1ULL<<(16+rows[i].y));
        }
    }
    bool occupancy(int j,int k,int s,int g4,int g8,int g16){
        if(!k){
            if((s&15) || g4<3 || g8<7 || g16<15) return true;
            witnesses++;
            uint64_t eq=rhs;
            for(int i=0;i<j;i++) if(pick[i]){
                auto [c,y]=rows[i];int a=pick[i];
                if(a==c) eq^=1ULL<<(16+y);
                else {
                    if(c>8) return false;
                    if(!(mono&(1<<y))){
                        mono|=1<<y;
                        if(!sys.add((1ULL<<(16+y))^((uint64_t(c&1))<<y))) return false;
                    }
                    if(a&1) eq^=1ULL<<y;
                }
            }
            return sys.add(eq);
        }
        if(k>tail[j]) return true;
        auto [c,y]=rows[j];
        int l=max(0,k-tail[j+1]), u=min(k,c);
        // Try partial use before endpoints to get short contradictions.
        int m=(l+u)/2;
        for(int i=0;i<=u-l;i++){
            int a=m+i;
            if(a>u) a=l+(a-u-1);
            pick[j]=a;
            auto &v=rowmin[c][a];
            if(!occupancy(j+1,k-a,s+a*y,g4+v[1]-1,g8+v[2]-1,g16+v[3]-1)) return false;
        }
        return true;
    }
};

I scored(const H &q){
    I dp[17][16]{};dp[0][0]=1;
    for(int y=0;y<16;y++) for(int a=0;a<q[y];a++)
        for(int k=16;k;k--) for(int s=0;s<16;s++) dp[k][(s+y)&15]+=dp[k-1][s];
    I p16=dp[16][0],p8=p16+dp[16][8],p4=p8+dp[16][4]+dp[16][12],p2=p4;
    for(int i=2;i<16;i+=4) p2+=dp[16][i];
    return 192*p16-48*p8-12*p4-3*p2-T;
}
struct PCounts {
    I seen=0, bad=0, compatible=0, chains=0, chainprofiles=0, noqual=0;
    int longest=0;
} pc[9];
#include <map>
map<H,I> memo;
ofstream pout;
void parity(const H &profile,I score,int support,bool refine){
    h=profile;
    PS p; auto &z=pc[support];z.seen++;
    if(!p.occupancy(0,16,0,0,0,0)){
        z.bad++;z.longest=max(z.longest,p.witnesses);return;
    }
    if(!p.witnesses) z.noqual++;
    if(!refine) {
        for(int v:h) pout<<v<<' ';
        pout<<score<<'\n';
        return;
    }
    bool hit=false;
    H e{};
    auto rec=[&](auto &&self,int j,uint32_t bits)->void{
        if(j==(int)p.rows.size()){
            if(!p.sys.accepts(bits)) return;
            z.compatible++;
            H q{};
            for(int y=0;y<16;y++) q[y]=h[y]-e[y]+e[y^8];
            auto it=memo.find(q);
            I sp=it==memo.end() ? memo.emplace(q,scored(q)).first->second : it->second;
            // M0 <= M1 <= 0, where 2 M1 = score + sp.
            if(score>sp || score+sp>0) return;
            z.chains++;hit=true;
            for(int v:h) pout<<v<<' ';
            for(int v:e) pout<<v<<' ';
            pout<<score<<' '<<sp<<'\n';
            return;
        }
        auto [c,y]=p.rows[j];
        for(int a=max(0,c-8);a<=min(8,c);a++){
            bool mono=p.mono&(1<<y);
            if(mono && a && a!=c) continue;
            uint32_t b=bits|(uint32_t(a&1)<<(16+y));
            if(mono && a) b|=1u<<y;
            e[y]=a;self(self,j+1,b);
        }
    };
    rec(rec,0,0);
    z.chainprofiles+=hit;
}
'''
driver = r'''
int main(int argc,char **argv){
    init();ifstream in(argv[1]);pout.open(argv[2]);
    H q; I s;
    while(in>>q[0]){
        for(int i=1;i<16;i++) in>>q[i];
        in>>s;
        int n=0;for(int i=0;i<8;i++) n+=(q[i]+q[i+8]>0);
        parity(q,s,n,atoi(argv[3]));
    }
    for(int i=0;i<9;i++) if(pc[i].seen){
        auto &z=pc[i];
        cout<<"support "<<i<<" input="<<z.seen<<" parity_contradictions="<<z.bad
            <<" longest_contradiction_witness_count="<<z.longest
            <<" profiles_without_qualifying_occupancy="<<z.noqual;
        if(atoi(argv[3])) cout<<" compatible_parity_splits="<<z.compatible
            <<" M1_chain_splits="<<z.chains<<" M1_chain_height_profiles="<<z.chainprofiles;
        cout<<endl;
    }
}
'''
def build(name, text):
    src = w / (name + ".cpp")
    src.write_text(text)
    subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(w / name)], check=True)
    return str(w / name)

par = build("parity", base[:base.index("void visit(")] + extra + driver)
subprocess.run([par, str(w/"support3.txt"), str(w/"chain3.txt"), "1"], check=True, timeout=55)
print("first M1 survivors:", flush=True)
with (w/"chain3.txt").open() as f:
    for _, line in zip(range(2), f): print(line.strip(), flush=True)

# Expand to four mod-8 sites. At the final split only one coefficient is
# needed, so contract directly against the signed binomial factor.
s = base.replace("if(i==(int)rs.size()){\n        ct.leaves++;",
                 "if(i==(int)rs.size()){\n        ct.leaves++;")
start = s.index("        ct.leaves++;")
stop = s.index("    int r=rs[i]", start)
leaf = s[start:stop]
leaf = leaf[:leaf.rindex("    }")].replace("I score=96*p[16][0]+offset;", "")
s = s[:s.index("void visit(")] + "void leaf(I score){\n    auto &ct=countBySupport[rs.size()];\n" + leaf + "}\n" + s[s.index("void visit("):]
start = s.index("    if(i==(int)rs.size()){", s.index("void visit("))
stop = s.index("    int r=rs[i]", start)
s = s[:start] + r'''
    if(i+1==(int)rs.size()){
        int r=rs[i],c=cs[i];
        I weights[17]{};
        for(int a=0;a<=min(c,16);a++){
            int t=r*a, j=(-t)&7;
            weights[a]=((j+t)&8)?-p[16-a][j]:p[16-a][j];
        }
        for(int u:us[i]){
            I d=0;
            for(int a=0;a<=min(c,16);a++) d+=weights[a]*factors[i][u][a];
            I score=96*d+offset;
            if(score>0){ct.cuts++;continue;}
            h[r]=u;h[r+8]=c-u;leaf(score);
        }
        h[r]=h[r+8]=0;
        return;
    }
''' + s[stop:]
s = s.replace("if(i==8){if(!rem) process();return;}",
              "if(i==8){if(!rem && nz==limitSupport) process();return;}")
fast = build("sieve_fast", s)
t = time.monotonic()
try:
    subprocess.run([fast, "4", str(w/"support4.txt")], check=True, timeout=160)
except subprocess.TimeoutExpired:
    print("Four-site tranche incomplete after 160 seconds; its file is not an exhaustive count.", flush=True)
else:
    print("four-site scoring seconds:", round(time.monotonic()-t, 2), flush=True)
    subprocess.run([par, str(w/"support4.txt"), str(w/"xor4.txt"), "0"], check=True, timeout=45)
    with (w/"xor4.txt").open() as f:
        print("first four-site profiles still requiring refinement:", [line.strip() for _,line in zip(range(2),f)])
```
