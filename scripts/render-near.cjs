// Render the Japanese Markdown proof locally. Requires Pandoc, Chromium,
// Node with KaTeX and Playwright, and Noto Serif/Sans CJK JP.
const fs = require('node:fs')
const path = require('node:path')
const {execFileSync} = require('node:child_process')
const {chromium} = require('playwright')
const root = path.resolve(__dirname, '..')
const short = process.argv.includes('--short')
const base = short ? 'short-proof' : 'near-linear'
const source = fs.readFileSync(path.join(root, 'docs', base+'.ja.md'), 'utf8')
const dest = process.argv.slice(2).find(x=>x!=='--short') || path.join(root,'docs',base+'.ja.pdf')
const title = source.match(/^# (.+)$/m)[1]
const pieces = source.split(/^<!-- page (.+?) -->\r?$/m).slice(1)
const pad = x => String(x).padStart(2,'0')
const render = body => execFileSync('pandoc',
  ['--from=markdown+tex_math_dollars+east_asian_line_breaks', '--to=html5',
   '--katex', '--wrap=none'], {input:body,encoding:'utf8'})
const pages = []
for (let j=0; j < pieces.length; j+=2) {
  const number = j/2+1
  const heading = pieces[j]
  const body = render(pieces[j+1])
  const footer = '<footer><span>重み付き二部マッチング</span><span>'+
    pad(number)+'　/　'+pad(pieces.length/2)+'</span></footer>'
  const header = '<header><span>組合せ最適化　　'+
    (heading.startsWith('付録')?'技術付録':'証明')+'</span><span>'+heading+'</span></header>'
  pages.push('<section id="pg'+number+'">'+header+'<main>'+body+'</main>'+footer+'</section>')
}
const dist = path.dirname(require.resolve('katex/dist/katex.min.js'))
const fonts = fs.readFileSync(path.join(dist,'katex.min.css'),'utf8')
  .replace(/url\((?:\.\/)?fonts\/([^)]*?\.woff2)\)/g, (_,f) =>
    'url(data:font/woff2;base64,'+fs.readFileSync(path.join(dist,'fonts',f)).toString('base64')+')')
const css = [
  '@page{size:A4;margin:0}',
  '*{box-sizing:border-box}',
  'body,html{margin:0;padding:0;background:#fff;color:#172536}',
  'body{font-family:"Noto Serif CJK JP",serif;-webkit-print-color-adjust:exact}',
  'section{width:210mm;height:297mm;position:relative;padding:21mm 18mm 18mm;break-after:page}',
  'section:last-of-type{break-after:auto}',
  'main{display:flow-root;overflow-wrap:anywhere;font-size:14.8px;line-height:1.68}',
  'header,footer,h1,h2,h3,h4,strong,table,pre,code{font-family:"Noto Sans CJK JP",sans-serif}',
  'header,footer{position:absolute;left:18mm;right:18mm;display:flex;justify-content:space-between;align-items:center;color:#516477;font-size:10.8px;letter-spacing:.055em}',
  'header{top:8.7mm;border-bottom:1.4px solid #397974;padding-bottom:2.45mm}',
  'header span:first-child{font-weight:700;color:#196660}',
  'footer{bottom:8.1mm;border-top:1px solid #bdcdce;padding-top:2.4mm}',
  'h1,h2,h3,h4{color:#112d46;font-weight:700;letter-spacing:.01em;line-height:1.5}',
  'h1{font-size:1.82em;line-height:1.42;margin:0 0 .55em}',
  'h1+p{font-size:.84em;color:#44596e;line-height:1.68}',
  'h2,h3,h4{margin:1.02em 0 .64em}',
  'h2,main>h3:first-child{font-size:1.34em;color:#0e314e}',
  'h3{font-size:1.15em;color:#125f5d}',
  'h4{font-size:1.06em;color:#125f5d}',
  'main>:first-child{margin-top:0}main>:last-child{margin-bottom:0}',
  'strong{color:#125956;font-weight:700}',
  'p,ul,ol,blockquote{margin:.65em 0}',
  'ol,ul{padding-left:1.55em}li{margin:.38em 0}',
  'li::marker{color:#146a64;font-weight:bold}li>p{margin:.35em 0}',
  'a{color:#116375;text-underline-offset:2px}',
  'table{border-collapse:collapse;width:100%;font-size:.9em;line-height:1.5;margin:1em 0}',
  'th,td{border-bottom:1px solid #c8d7d7;text-align:left;padding:.39em .72em;vertical-align:top}',
  'th{font-weight:600;color:#164e52;background:#e5f0ef;border-top:1px solid #91b1ac}',
  'code{font-family:"DejaVu Sans Mono","Noto Sans CJK JP",monospace;font-size:.86em;color:#0b545b}',
  'pre{padding:.75em .95em;margin:.8em 0;background:#eff5f6;border-left:2px solid #7daba9;line-height:1.55;white-space:pre-wrap}',
  'pre code{color:#122d42;font-size:.88em}',
  '.math.display{display:block;margin:.7em 0;text-align:center}',
  '.math .katex{font-size:1.075em}.math .katex-display{margin:0}',
  '.math.display .katex{font-size:1.12em}.math.inline{white-space:nowrap}',
  '.katex .cjk_fallback{font-family:"Noto Serif CJK JP",serif}',
  'section:first-of-type .math.display{color:#0d4e54;background:#eff6f5;padding:.62em;font-size:1.22em;border-left:3px solid #247874}',
  'section:first-of-type h2{margin-top:1.2em}section:first-of-type p{margin:.83em 0}'
].join('\n')
async function run(){
  const browser = await chromium.launch({
    executablePath:process.env.CHROMIUM || '/usr/bin/chromium',
    args:process.env.CHROME_NO_SANDBOX ? ['--no-sandbox'] : []
  })
  try {
    const page = await browser.newPage()
    await page.setContent('<!doctype html><html lang="ja"><meta charset="utf-8"><title>'+
      title+'</title>'+
      '<style>'+fonts+'\n'+css+'</style><body>'+pages.join('')+'</body></html>')
    await page.addScriptTag({path:path.join(dist,'katex.min.js')})
    const {rows,errors} = await page.evaluate(async()=>{
      const errors=[],rows=[]
      const h=document.querySelector('h1')
      if(h.textContent.length>21)h.innerHTML='重み付き二部マッチングの<br>強多項式ほぼ線形時間アルゴリズム'
      for(const el of document.querySelectorAll('span.math')){
        const tex=el.textContent.trim()
        try {
          katex.render(tex,el,{displayMode:el.classList.contains('display'),
            output:'html',strict:'ignore',throwOnError:true})
        } catch(err) {errors.push(String(err))}
      }
      document.querySelectorAll('colgroup').forEach(n=>n.remove())
      await document.fonts.ready
      let i=0
      for(const m of document.querySelectorAll('main')){
        ++i
        const maxh=256*96/25.4
        let s=document.title.includes("短い証明") ? 17.05 : 16.25
        const fit=()=>{
          m.style.fontSize=s.toFixed(2)+'px'
          for(const el of m.querySelectorAll('.display')) {
            el.style.fontSize=''
            const r=el.querySelector('.katex')
            const w=r ? r.getBoundingClientRect().width:el.scrollWidth
            const goal=el.clientWidth-15
            if(w>goal)el.style.fontSize=(goal/(w+2)).toFixed(3)+'em'
          }
        }
        fit()
        while(m.offsetHeight>maxh&&s>12){s-=.05;fit()}
        const sizes=[...m.querySelectorAll('.display')].map(e=>parseFloat(e.style.fontSize)||1)
        let mx=0
        for(const e of m.querySelectorAll('span.math.inline, table, pre, .katex-display > .katex > .katex-html > .base')){
          const rc=e.getBoundingClientRect(),rm=m.getBoundingClientRect()
          mx=Math.max(mx,rc.right-rm.right,rm.left-rc.left)
        }
        const width=Math.max(m.scrollWidth-m.clientWidth,Math.ceil(mx))
        rows.push([i,s.toFixed(2),m.offsetHeight,width,Math.min(...sizes,1).toFixed(2),
          m.parentNode.querySelector('header span:last-child').innerText].join('\t'))
        if(width>4||m.offsetHeight>maxh+1||s<13.1||Math.min(...sizes)<.755)
          errors.push('Inspect page '+i)
      }
      return {rows,errors}
    })
    console.log(rows.join('\n'))
    const output=await page.pdf({printBackground:true,preferCSSPageSize:true,outline:true,tagged:true})
    if(!errors.length)fs.writeFileSync(dest,output)
    if(errors.length){console.error(errors); process.exitCode=1}
  } finally {await browser.close()}
}
run().catch(e=>{console.error(e);process.exit(1)})
