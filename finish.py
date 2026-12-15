"""Generate running heads and folios in ReportLab, preserving TeX links."""

from io import BytesIO
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

manuscript = PdfReader("tmp/main.pdf")
n = len(manuscript.pages)
width, height = map(float, manuscript.pages[0].mediabox[2:])
margin = width * 26 / 210
teal, gray, rule = map(HexColor, ["#096760", "#415766", "#B9CFCD"])
buffer = BytesIO()
heads = Canvas(buffer, pagesize=(width, height), invariant=1)
for i in range(1, n + 1):
    heads.setStrokeColor(teal)
    heads.setLineWidth(0.85)
    heads.line(margin, height - 48, width - margin, height - 48)
    heads.setFillColor(teal)
    heads.setFont("Helvetica-Bold", 8)
    heads.drawString(margin, height - 38, "FINITE SEMIFIELDS")
    heads.setFillColor(gray)
    heads.setFont("Helvetica", 8)
    heads.drawRightString(width - margin, height - 38, "BUDAGHYAN–HELLESETH ISOTOPY")
    heads.setStrokeColor(rule)
    heads.setLineWidth(0.5)
    heads.line(margin, 47, width - margin, 47)
    heads.drawString(margin, 32, "Research draft    /    15 December 2026")
    heads.setFillColor(teal)
    heads.setFont("Helvetica-Bold", 8.4)
    heads.drawRightString(width - margin, 32, f"{i}    /    {n}")
    heads.showPage()
heads.save()
buffer.seek(0)
running = PdfReader(buffer)
out = PdfWriter(clone_from=manuscript)
for a, b in zip(out.pages, running.pages):
    a.merge_page(b)
name = Path("output/pdf/paired-exponents.pdf")
name.parent.mkdir(parents=True, exist_ok=True)
with name.open("wb") as f:
    out.write(f)
doc = PdfReader(name)
assert len(doc.pages) == n and len(doc.outline) >= 3
assert all(
    p.get("/Annots") is None or isinstance(p["/Annots"], list) for p in doc.pages
)
links = {
    a.get_object().get("/A", {}).get("/URI", "")
    for p in doc.pages
    for a in (p.get("/Annots") or [])
}
links.discard("")
assert len(links) >= 5, links
print("Pages", n, "external references", len(links))
