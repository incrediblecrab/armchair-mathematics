```python
from pathlib import Path
import shutil, subprocess

w = Path("/tmp/egz13_qk_pk64q")
old = (w / "triples.cpp").read_text()
head = old[:old.index("I profiles[7]")]
search = old[old.index("struct Search"):old.index("int main()")]
search = search.replace("profiles[d]+=orbit;", "").replace("I w=orbit*liftCount[d][zeros];", "").replace("tables[d]+=w;", "").replace("missing[d]+=orbit; missTables[d]+=w;", "screen(d,b,orbit);")

extra = r'''
// Test a tree-independent subfamily of the specified histogram.
// y=t+3z, where t is a fixed ternary kernel word and t<=x mod 3.
// If the |z|-layer for floor(x/3) covers F_3^5, every twist has a hit:
// u is fixed by t, while z realizes every possible carry.
struct Word {int l; unsigned mask;};
vector<Word> words;
vector<int> ed;
int support;
FILE* remfile;
I tested[7]{}, passed[7]{}, fails[7]{}, hardFloors[7]{}, allFloors[7]{};
I peaks[7][244]{};
int rp[24][9], stride_[24], sh1[24], sh2[24];
unsigned mask1[24],mask2[24];
void prep(){
    for(int e=0;e<24;e++){
        int r=e/6,c=e%6,rs=r<2?1:3,cs=c<2?1:c<4?3:9;
        for(int p=0;p<9;p++) rp[e][p]=p+(((p/rs%3+(r%2?2:1))%3)-p/rs%3)*rs;
        for(int k=0;k<27;k++){
            int dest=k+(((k/cs%3+(c%2?2:1))%3)-k/cs%3)*cs;
            if(dest>k) {mask1[e]|=1u<<k; sh1[e]=dest-k;}
            else {mask2[e]|=1u<<k; sh2[e]=k-dest;}
        }
    }
}
struct Lift {
    vector<unsigned> masks;
    unsigned bcode=0;
    int d,orbit;
    bool anyfail=false;
    void rec(int i,int delta,unsigned ban) {
        if(i==13){
            if(delta) return;
            tested[d]+=orbit;
            for(unsigned m:masks) if(!(m&ban)){passed[d]+=orbit;return;}
            anyfail=true; fails[d]+=orbit;
            uint32_t row[4]={(unsigned)support,bcode,ban,(unsigned)orbit};
            assert(fwrite(row,sizeof(row),1,remfile)==1);
            return;
        }
        int lim=((bcode>>(2*i))&3)?2:1;
        for(int j=max(0,delta-2*(12-i)); j<=min(lim,delta); j++)
            rec(i+1,delta-j,ban|(j?1u<<(13+i):0)|(j==2?1u<<i:0));
    }
};
void screen(int d,const int*b,int orbit){
    assert(d==5||d==6);
    allFloors[d]+=orbit;
    unsigned dp[16][9]{}; dp[0][0]=1;
    int len=0;
    Lift a; a.d=d; a.orbit=orbit;
    for(int i=0;i<13;i++){
        int e=ed[i];
        a.bcode|=unsigned(b[i])<<(2*i);
        for(int j=0;j<b[i];j++){
            ++len;
            for(int l=min(len,15);l>=1;l--)for(int p=0;p<9;p++){
                unsigned v=dp[l-1][p];
                dp[l][rp[e][p]]|=((v&mask1[e])<<sh1[e])|((v&mask2[e])>>sh2[e]);
            }
        }
    }
    assert(!(dp[15][0]&1));
    bool full[16]{}; int peak=0;
    for(int l=7;l<=15;l++){
        int n=0; for(unsigned v:dp[l])n+=__builtin_popcount(v);
        full[l]=n==243; peak=max(peak,n);
    }
    peaks[d][peak]+=orbit;
    if(peak==243) for(auto v:words) if(full[v.l])a.masks.push_back(v.mask);
    a.rec(0,19-3*d,0);
    if(a.anyfail)hardFloors[d]+=orbit;
}
'''
tail = r'''
int main(){
    prep();
    remfile=fopen("after_full.bin","wb"); assert(remfile);
    FILE*f=fopen("hard.tsv","r"); assert(f);
    int m,o,d; char buf[64]; int nr=0;
    while(fscanf(f,"%d%d%d%63s",&m,&o,&d,buf)==4){
        support=m; ed.clear(); words.clear();
        for(int i=0;i<24;i++)if(m>>i&1)ed.push_back(i);
        Kernel(ed).enumerate([&](const array<int,13>&t,int sum){
            assert(sum%3==0);
            unsigned mask=0;
            for(int i=0;i<13;i++){
                if(t[i])mask|=1u<<i;
                if(t[i]==2)mask|=1u<<(13+i);
            }
            words.push_back({(45-sum)/3,mask});
        });
        Search s(ed,o); s.visit(0,0,0,s.nwit!=0);
        ++nr;
    }
    fclose(f); fclose(remfile);
    printf("support orbits processed %d\n",nr);
    for(int d:{5,6}){
        printf("sum b %d : labelled input floors %lld, input 85-tables %lld, excluded for EVERY tree and twist by one full layer %lld, remaining tables %lld, remaining floors %lld\n",
            26-d,allFloors[d],tested[d],passed[d],fails[d],hardFloors[d]);
        printf("peak slice sizes (size:labelled floor profiles):");
        for(int n=0;n<=243;n++) if(peaks[d][n])printf(" %d:%lld",n,peaks[d][n]);
        puts("");
    }
    assert(tested[5]==722575392 && tested[6]==806687232);
}
'''
(w / "full.cpp").write_text(head + extra + search + tail)
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-O3","-std=c++17","full.cpp","-o","full"],cwd=w,check=True)
subprocess.run(["./full"],cwd=w,check=True,timeout=275)
print("remaining records before support-orbit expansion:", (w/"after_full.bin").stat().st_size//16)
```
