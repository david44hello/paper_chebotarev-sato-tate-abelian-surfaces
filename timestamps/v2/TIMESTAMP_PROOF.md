# Cryptographic Timestamp Proof — paper_chebotarev-sato-tate-abelian-surfaces (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_chebotarev-sato-tate-abelian-surfaces (v2)`
- **Proof Package Generated:** `2026-12-23 13:50:47 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d964f2c68a6ecc24b46dcad2c2967554a09c3b6ff316c50ce79388912dd0c98c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:50:46 UTC** (signed by DigiCert, serial `0x9F9CD463D8E93638C0E01F4FEE984FB6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf` | 657,376 | `65cf5b66b9e01432dca71f1cecf647aba23a6482e79a090e1e85a38d8b66a21e` |
| `chebotarev_sato_tate_abelian_surfaces_v2_source.zip` | 59,679 | `2044a7cfd8e73b0d6a3cc78a1982205bc231722bff073e8cac0e71f1998e24de` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d964f2c68a6ecc24b46dcad2c2967554a09c3b6ff316c50ce79388912dd0c98c`) at **`2026-12-23 13:50:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf.tsr` certifies `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf` (SHA-256 `65cf5b66b9e01432dca71f1cecf647aba23a6482e79a090e1e85a38d8b66a21e`) at **`2026-12-23 13:50:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d964f2c68a6ecc24b46dcad2c2967554a09c3b6ff316c50ce79388912dd0c98c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf.ots` certifies `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf` (SHA-256 `65cf5b66b9e01432dca71f1cecf647aba23a6482e79a090e1e85a38d8b66a21e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567639
- **GitHub:** https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25567639`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_chebotarev-sato-tate-abelian-surfaces`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_chebotarev-sato-tate-abelian-surfaces (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf` and `chebotarev_sato_tate_abelian_surfaces_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
